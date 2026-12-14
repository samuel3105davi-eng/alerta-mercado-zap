#!/usr/bin/env python3
"""
Alerta Mercado Zap v5.2
- Cotacoes em tempo real (TradingView Scanner Futuros/Forex + Binance Batch + Yahoo fallback)
- Traducao automatica para Portugues (pt-BR) de noticias estrangeiras e eventos do calendario
- Resumo do Dia expansivel (Abertura / Meio de Pregao / Fechamento) com envio no WhatsApp
- Agenda do Dia / Calendario Economico com bandeiras, destaque de alto impacto e alertas 15m antes
"""

import concurrent.futures
import email.utils
import hashlib
import io
import json
import os
import re
import shutil
import socket
import sys
import zipfile
import sqlite3
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

APP_VERSION = "v7.4"
BASE_DIR = Path(__file__).resolve().parent
DB_PATH = Path(os.environ.get("DB_PATH", str(BASE_DIR / "alerts.db")))
STATIC_DIR = BASE_DIR / "static"
PORT = int(os.environ.get("PORT", "8080"))
ACCESS_PIN = os.environ.get("ACCESS_PIN", "").strip()
BRT_TZ = timezone(timedelta(hours=-3))

db_lock = threading.Lock()
cache_lock = threading.Lock()
news_lock = threading.Lock()
cal_lock = threading.Lock()
trans_lock = threading.Lock()
check_event = threading.Event()

quote_cache: dict[tuple[str, str], dict] = {}
last_good_cache: dict[tuple[str, str], dict] = {}
news_cache: dict = {"ts": 0.0, "items": []}
cal_cache: dict = {"ts": 0.0, "items": []}
trans_cache: dict[str, str] = {}

QUOTE_TTL_SEC = 1.5
NEWS_TTL_SEC = 150
CAL_TTL_SEC = 600

TV_FOREX_MAP = {
    "AUDUSD=X": "FX:AUDUSD",
    "NZDUSD=X": "FX:NZDUSD",
    "GBPUSD=X": "FX:GBPUSD",
    "USDCAD=X": "FX:USDCAD",
    "EURUSD=X": "FX:EURUSD",
    "USDJPY=X": "FX:USDJPY",
    "USDCHF=X": "FX:USDCHF",
    "USDMXN=X": "FX:USDMXN",
    "USDBRL=X": "FX_IDC:USDBRL",
}

TV_GLOBAL_MAP = {
    "DX-Y.NYB": "TVC:DXY",
    "^VIX": "TVC:VIX",
    "US10Y": "TVC:US10Y",
    "US02Y": "TVC:US02Y",
    "US30Y": "TVC:US30Y",
    "ZN=F": "CBOT:ZN1!",
    "ZB=F": "CBOT:ZB1!",
    "ZQ=F": "CBOT:ZQ1!",
    "ZT=F": "CBOT:ZT1!",
    "^BVSP": "BMFBOVESPA:IBOV",
    "WIN=F": "BMFBOVESPA:WIN1!",
    "DI11!": "BMFBOVESPA:DI11!",
    "DI1F27": "BMFBOVESPA:DI1F2027",
    "DI1F28": "BMFBOVESPA:DI1F2028",
    "DI1F29": "BMFBOVESPA:DI1F2029",
    "DI1F30": "BMFBOVESPA:DI1F2030",
    "DI1F31": "BMFBOVESPA:DI1F2031",
    "DI1F33": "BMFBOVESPA:DI1F2033",
    "BR10Y": "TVC:BR10Y",
    "^GSPC": "CME_MINI:ES1!",
    "ES=F": "CME_MINI:ES1!",
    "NQ=F": "CME_MINI:NQ1!",
    "RTY=F": "CME_MINI:RTY1!",
    "YM=F": "CBOT_MINI:YM1!",
    "^HSI": "TVC:HSI",
    "CN50": "TVC:CN50",
    "^N225": "TVC:NI225",
    "^GDAXI": "TVC:DEU40",
    "^FTSE": "TVC:UKX",
    "^STOXX50E": "TVC:SX5E",
    "GC=F": "COMEX:GC1!",
    "BZ=F": "ICEEUR:BRN1!",
    "CL=F": "NYMEX:CL1!",
}

YAHOO_FUTURES_FALLBACK = {
    "^GSPC": "ES=F",
    "US10Y": "^TNX",
    "US30Y": "^TYX",
}


def fetch_awesomeapi_usdbrl() -> dict | None:
    try:
        req = urllib.request.Request(
            "https://economia.awesomeapi.com.br/json/last/USD-BRL",
            headers={"User-Agent": "AlertaMercadoZap/6.3"},
        )
        with urllib.request.urlopen(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
            row = data.get("USDBRL")
            if row and row.get("bid"):
                q = {
                    "symbol": "USDBRL=X",
                    "source": "awesomeapi",
                    "price": float(row["bid"]),
                    "change_pct": round(float(row.get("pctChange", 0.0)), 2),
                    "high": float(row["high"]) if row.get("high") else None,
                    "low": float(row["low"]) if row.get("low") else None,
                    "market_closed": False,
                }
                _store_quote("USDBRL=X", "yahoo", q)
                return q
    except Exception:
        pass
    return None

DEFAULT_WATCHLIST = [
    ("USDBRL=X", "USD/BRL", "Brasil", "yahoo"),
    ("WIN=F", "Mini Indice (WIN)", "Brasil", "yahoo"),
    ("^BVSP", "Ibovespa (B3)", "Brasil", "yahoo"),
    ("DI11!", "DI1 Futuro Atual (B3)", "Brasil", "yahoo"),
    ("DI1F27", "DI1 Jan/27 (B3)", "Brasil", "yahoo"),
    ("DI1F28", "DI1 Jan/28 (B3)", "Brasil", "yahoo"),
    ("DI1F29", "DI1 Jan/29 (B3)", "Brasil", "yahoo"),
    ("DI1F30", "DI1 Jan/30 (B3)", "Brasil", "yahoo"),
    ("DI1F31", "DI1 Jan/31 (B3)", "Brasil", "yahoo"),
    ("DI1F33", "DI1 Jan/33 (B3)", "Brasil", "yahoo"),
    ("BR10Y", "Juros Brasil 10A (BR10Y)", "Brasil", "yahoo"),
    ("^VIX", "VIX (Volatilidade)", "Juros & VIX", "yahoo"),
    ("US10Y", "Juros EUA 10A (US10Y)", "Juros & VIX", "yahoo"),
    ("US02Y", "Juros EUA 2A (US02Y)", "Juros & VIX", "yahoo"),
    ("US30Y", "Juros EUA 30A (US30Y)", "Juros & VIX", "yahoo"),
    ("ZN=F", "T-Note 10A Fut (ZN)", "Juros & VIX", "yahoo"),
    ("ZB=F", "T-Bond 30A Fut (ZB)", "Juros & VIX", "yahoo"),
    ("ZQ=F", "Fed Funds Fut (ZQ)", "Juros & VIX", "yahoo"),
    ("ZT=F", "T-Note 2A Fut (ZT)", "Juros & VIX", "yahoo"),
    ("DX-Y.NYB", "DXY (Dolar)", "Indices", "yahoo"),
    ("^GSPC", "S&P 500 Futuro (ES)", "Indices", "yahoo"),
    ("NQ=F", "Nasdaq 100 Futuro (NQ)", "Indices", "yahoo"),
    ("RTY=F", "Russell 2000 Fut (RTY)", "Indices", "yahoo"),
    ("YM=F", "Dow Jones Fut (YM)", "Indices", "yahoo"),
    ("^HSI", "HK50 (Hang Seng)", "Indices", "yahoo"),
    ("CN50", "China A50 (CN50)", "Indices", "yahoo"),
    ("^N225", "Nikkei 225 (JP225)", "Indices", "yahoo"),
    ("^GDAXI", "DAX 40 (DE40)", "Indices", "yahoo"),
    ("^FTSE", "FTSE 100 (UK100)", "Indices", "yahoo"),
    ("^STOXX50E", "Euro Stoxx 50 (EU50)", "Indices", "yahoo"),
    ("EURUSD=X", "EUR/USD", "Forex", "yahoo"),
    ("GBPUSD=X", "GBP/USD", "Forex", "yahoo"),
    ("USDJPY=X", "USD/JPY", "Forex", "yahoo"),
    ("AUDUSD=X", "AUD/USD", "Forex", "yahoo"),
    ("NZDUSD=X", "NZD/USD", "Forex", "yahoo"),
    ("USDCAD=X", "USD/CAD", "Forex", "yahoo"),
    ("USDCHF=X", "USD/CHF", "Forex", "yahoo"),
    ("USDMXN=X", "USD/MXN", "Forex", "yahoo"),
    ("GC=F", "Ouro Futuro", "Commodities", "yahoo"),
    ("BZ=F", "Brent Futuro", "Commodities", "yahoo"),
    ("CL=F", "WTI Futuro", "Commodities", "yahoo"),
    ("BTCUSDT", "Bitcoin", "Cripto", "binance"),
    ("ETHUSDT", "Ethereum", "Cripto", "binance"),
    ("SOLUSDT", "Solana", "Cripto", "binance"),
]

DEFAULT_PINNED = {"EURUSD=X", "DX-Y.NYB", "USDBRL=X", "^VIX", "BTCUSDT"}

NEWS_FEEDS = [
    {
        "name": "REUTERS",
        "category": "Mercado",
        "lang": "auto",
        "url": "https://news.google.com/rss/search?q=site:reuters.com+(markets+OR+fed+OR+dollar+OR+oil+OR+geopolitics)&hl=pt-BR&gl=BR&ceid=BR:pt-419",
    },
    {
        "name": "CNBC",
        "category": "Mercado",
        "lang": "en",
        "url": "https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=20910258",
    },
    {
        "name": "INFOMONEY",
        "category": "Brasil",
        "lang": "pt",
        "url": "https://www.infomoney.com.br/feed/",
    },
    {
        "name": "BBC WORLD",
        "category": "Geopolitica",
        "lang": "en",
        "url": "https://feeds.bbci.co.uk/news/world/rss.xml",
    },
    {
        "name": "AL JAZEERA",
        "category": "Geopolitica",
        "lang": "en",
        "url": "https://www.aljazeera.com/xml/rss/all.xml",
    },
    {
        "name": "MACRO BR",
        "category": "Brasil",
        "lang": "pt",
        "url": "https://news.google.com/rss/search?q=dolar+OR+selic+OR+copom+OR+ipca+OR+ibovespa&hl=pt-BR&gl=BR&ceid=BR:pt-419",
    },
    {
        "name": "GEOPOLITICA",
        "category": "Geopolitica",
        "lang": "en",
        "url": "https://news.google.com/rss/search?q=geopolitics+OR+opec+OR+tariff+OR+central+bank+OR+middle+east&hl=en-US&gl=US&ceid=US:en",
    },
]


def now_brt() -> datetime:
    return datetime.now(BRT_TZ)


def local_now_str() -> str:
    return now_brt().strftime("%d/%m %H:%M:%S")


PT_FIN_REPLACEMENTS = [
    (r"\bReserva Alimentada\b", "Federal Reserve (Fed)"),
    (r"\bAlimentado\b", "Fed"),
    (r"\bFolha de pagamento não agrícola\b", "Payroll (Emprego Não-Agrícola)"),
    (r"\bFolhas de pagamento não agrícolas\b", "Payroll (Emprego Não-Agrícola)"),
    (r"\bPedidos iniciais de auxílio-desemprego\b", "Pedidos Iniciais de Seguro-Desemprego"),
    (r"\bEstoques de Petróleo Bruto\b", "Estoques de Petróleo (EIA)"),
    (r"\brendimentos do Tesouro\b", "yields dos Treasuries"),
    (r"\brendimento do Tesouro\b", "yield do Treasury"),
    (r"\bTaxa de Fundos Federais\b", "Taxa de Juros do Fed"),
    (r"\bOPEP\+", "OPEP+"),
]


def clean_pt_translation(text: str) -> str:
    out = (text or "").strip()
    for pat, repl in PT_FIN_REPLACEMENTS:
        out = re.sub(pat, repl, out, flags=re.IGNORECASE)
    return out


def _save_translations_db(pairs: list[tuple[str, str]]) -> None:
    if not pairs:
        return
    now_s = local_now_str()
    try:
        with db_lock:
            conn = get_conn()
            try:
                conn.executemany(
                    "INSERT OR REPLACE INTO translations (src, pt, updated_at) VALUES (?, ?, ?)",
                    [(s, p, now_s) for s, p in pairs],
                )
                conn.commit()
            finally:
                conn.close()
    except Exception:
        pass


def translate_to_pt(text: str, source_lang: str = "auto") -> str:
    clean = (text or "").strip()
    if not clean or source_lang == "pt":
        return clean
    with trans_lock:
        if clean in trans_cache:
            return trans_cache[clean]
    res = translate_batch_to_pt([clean], source_lang)
    return res[0] if res else clean


def translate_batch_to_pt(texts: list[str], source_lang: str = "auto") -> list[str]:
    if not texts:
        return []
    out = list(texts)
    missing_idx: list[int] = []
    with trans_lock:
        for i, t in enumerate(texts):
            clean = (t or "").strip()
            if not clean or source_lang == "pt":
                out[i] = clean
            elif clean in trans_cache:
                out[i] = trans_cache[clean]
            else:
                missing_idx.append(i)

    if not missing_idx:
        return out

    SEP = "\n[[[SEP]]]\n"
    chunk_size = 12
    batches = [missing_idx[i : i + chunk_size] for i in range(0, len(missing_idx), chunk_size)]
    new_pairs: list[tuple[str, str]] = []

    def _run_batch(idxs: list[int]) -> list[tuple[int, str, str]]:
        joined = SEP.join(texts[idx].strip() for idx in idxs)
        try:
            params = urllib.parse.urlencode(
                {"client": "gtx", "sl": source_lang, "tl": "pt", "dt": "t", "q": joined}
            )
            url = f"https://translate.googleapis.com/translate_a/single?{params}"
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=6) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                full_pt = "".join(seg[0] for seg in data[0] if seg and seg[0])
                parts = [p.strip() for p in re.split(r"\s*\[\[\[SEP\]\]\]\s*", full_pt)]
                if len(parts) == len(idxs):
                    return [(idxs[k], texts[idxs[k]].strip(), clean_pt_translation(parts[k])) for k in range(len(idxs))]
        except Exception:
            pass
        # Fallback individual para este lote caso o separador seja alterado
        res_list = []
        for idx in idxs:
            orig = texts[idx].strip()
            try:
                params = urllib.parse.urlencode(
                    {"client": "gtx", "sl": source_lang, "tl": "pt", "dt": "t", "q": orig}
                )
                url = f"https://translate.googleapis.com/translate_a/single?{params}"
                req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=4) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                    pt = clean_pt_translation("".join(seg[0] for seg in data[0] if seg and seg[0]))
                    res_list.append((idx, orig, pt or orig))
            except Exception:
                res_list.append((idx, orig, orig))
        return res_list

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for batch_res in pool.map(_run_batch, batches):
            for idx, orig, pt in batch_res:
                out[idx] = pt
                if pt and pt != orig:
                    new_pairs.append((orig, pt))

    if new_pairs:
        with trans_lock:
            if len(trans_cache) > 2500:
                trans_cache.clear()
            for orig, pt in new_pairs:
                trans_cache[orig] = pt
        _save_translations_db(new_pairs)

    return out


def get_local_ip() -> str:
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "127.0.0.1"


def get_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(str(DB_PATH), timeout=15.0, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    return conn


def init_db() -> None:
    with db_lock:
        conn = get_conn()
        try:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS config (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS alerts (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    symbol TEXT NOT NULL,
                    label TEXT NOT NULL,
                    source TEXT NOT NULL,
                    condition TEXT NOT NULL,
                    target_price REAL NOT NULL,
                    mode TEXT NOT NULL DEFAULT 'once',
                    cooldown_min INTEGER NOT NULL DEFAULT 15,
                    active INTEGER NOT NULL DEFAULT 1,
                    last_price REAL,
                    last_checked TEXT,
                    triggered_at TEXT,
                    last_notified_ts REAL DEFAULT 0,
                    notes TEXT DEFAULT ''
                );
                CREATE TABLE IF NOT EXISTS watchlist (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    symbol TEXT NOT NULL UNIQUE,
                    label TEXT NOT NULL,
                    category TEXT NOT NULL DEFAULT 'Outros',
                    source TEXT NOT NULL DEFAULT 'auto',
                    sort_order INTEGER NOT NULL DEFAULT 0,
                    pinned INTEGER NOT NULL DEFAULT 0
                );
                CREATE TABLE IF NOT EXISTS news_alerts (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    keyword TEXT NOT NULL UNIQUE,
                    active INTEGER NOT NULL DEFAULT 1,
                    created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS sent_news (
                    hash TEXT PRIMARY KEY,
                    title TEXT NOT NULL,
                    sent_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS sent_events (
                    key TEXT PRIMARY KEY,
                    sent_at TEXT NOT NULL
                );
                PRAGMA journal_mode=WAL;
                PRAGMA synchronous=NORMAL;
                CREATE TABLE IF NOT EXISTS translations (
                    src TEXT PRIMARY KEY,
                    pt TEXT NOT NULL,
                    updated_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS logs (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    created_at TEXT NOT NULL,
                    level TEXT NOT NULL,
                    message TEXT NOT NULL
                );
                """
            )
            defaults = [
                ("phone", ""),
                ("apikey", ""),
                ("interval_sec", "60"),
                ("briefing_open", "1"),
                ("briefing_mid", "1"),
                ("briefing_close", "1"),
                ("cal_alert_high", "1"),
                ("cal_currencies", "USD,EUR,GBP,JPY,BRL"),
            ]
            for k, v in defaults:
                conn.execute(
                    "INSERT OR IGNORE INTO config (key, value) VALUES (?, ?)", (k, v)
                )
            cols_wl = {r["name"] for r in conn.execute("PRAGMA table_info(watchlist)").fetchall()}
            if "sort_order" not in cols_wl:
                conn.execute("ALTER TABLE watchlist ADD COLUMN sort_order INTEGER NOT NULL DEFAULT 0")
            if "pinned" not in cols_wl:
                conn.execute("ALTER TABLE watchlist ADD COLUMN pinned INTEGER NOT NULL DEFAULT 0")
            count = conn.execute("SELECT COUNT(*) FROM watchlist").fetchone()[0]
            if count == 0:
                for idx, (sym, lbl, cat, src_name) in enumerate(DEFAULT_WATCHLIST):
                    conn.execute(
                        "INSERT OR IGNORE INTO watchlist (symbol, label, category, source, sort_order, pinned) VALUES (?, ?, ?, ?, ?, ?)",
                        (sym, lbl, cat, src_name, idx + 1, 1 if sym in DEFAULT_PINNED else 0),
                    )
            else:
                # Garante sort_order preenchido e insere novos ativos globais/DI1/Juros se ainda nao existirem
                conn.execute("UPDATE watchlist SET sort_order = id WHERE sort_order = 0")
                max_ord = conn.execute("SELECT COALESCE(MAX(sort_order), 0) FROM watchlist").fetchone()[0]
                for sym, lbl, cat, src_name in DEFAULT_WATCHLIST:
                    exists = conn.execute("SELECT id FROM watchlist WHERE symbol = ?", (sym,)).fetchone()
                    if not exists:
                        max_ord += 1
                        conn.execute(
                            "INSERT OR IGNORE INTO watchlist (symbol, label, category, source, sort_order, pinned) VALUES (?, ?, ?, ?, ?, ?)",
                            (sym, lbl, cat, src_name, max_ord, 1 if sym in DEFAULT_PINNED else 0),
                        )
                    else:
                        conn.execute("UPDATE watchlist SET category = ? WHERE symbol = ? AND category = 'Macro'", (cat, sym))
                pinned_cnt = conn.execute("SELECT COUNT(*) FROM watchlist WHERE pinned = 1").fetchone()[0]
                if pinned_cnt == 0:
                    for ps in DEFAULT_PINNED:
                        conn.execute("UPDATE watchlist SET pinned = 1 WHERE symbol = ?", (ps,))
            rows_tr = conn.execute("SELECT src, pt FROM translations ORDER BY updated_at DESC LIMIT 2000").fetchall()
            with trans_lock:
                for r in rows_tr:
                    trans_cache[r["src"]] = r["pt"]
            conn.commit()
        finally:
            conn.close()


def add_log(level: str, message: str) -> None:
    with db_lock:
        conn = get_conn()
        try:
            conn.execute(
                "INSERT INTO logs (created_at, level, message) VALUES (?, ?, ?)",
                (local_now_str(), level.upper(), message[:500]),
            )
            conn.execute(
                "DELETE FROM logs WHERE id NOT IN (SELECT id FROM logs ORDER BY id DESC LIMIT 120)"
            )
            conn.commit()
        finally:
            conn.close()


def get_config() -> dict:
    with db_lock:
        conn = get_conn()
        try:
            rows = conn.execute("SELECT key, value FROM config").fetchall()
            cfg = {r["key"]: r["value"] for r in rows}
            return {
                "phone": cfg.get("phone", ""),
                "apikey": cfg.get("apikey", ""),
                "interval_sec": int(cfg.get("interval_sec", "60") or "60"),
                "briefing_open": cfg.get("briefing_open", "1") == "1",
                "briefing_mid": cfg.get("briefing_mid", "1") == "1",
                "briefing_close": cfg.get("briefing_close", "1") == "1",
                "cal_alert_high": cfg.get("cal_alert_high", "1") == "1",
                "cal_currencies": cfg.get("cal_currencies", "USD,EUR,GBP,JPY,BRL"),
            }
        finally:
            conn.close()


def save_config(body: dict) -> dict:
    current = get_config()
    clean_phone = re.sub(r"\D", "", body.get("phone", current["phone"]) or "")
    clean_key = (body.get("apikey", current["apikey"]) or "").strip()
    safe_interval = max(15, min(3600, int(body.get("interval_sec", current["interval_sec"]) or 60)))

    updates = {
        "phone": clean_phone,
        "apikey": clean_key,
        "interval_sec": str(safe_interval),
        "briefing_open": "1" if body.get("briefing_open", current["briefing_open"]) else "0",
        "briefing_mid": "1" if body.get("briefing_mid", current["briefing_mid"]) else "0",
        "briefing_close": "1" if body.get("briefing_close", current["briefing_close"]) else "0",
        "cal_alert_high": "1" if body.get("cal_alert_high", current["cal_alert_high"]) else "0",
        "cal_currencies": (body.get("cal_currencies", current["cal_currencies"]) or "USD,EUR,BRL").upper(),
    }
    with db_lock:
        conn = get_conn()
        try:
            for k, v in updates.items():
                conn.execute(
                    "INSERT INTO config (key, value) VALUES (?, ?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                    (k, v),
                )
            conn.commit()
        finally:
            conn.close()
    check_event.set()
    return get_config()


def detect_source(symbol: str, requested_source: str = "auto") -> str:
    if requested_source in ("binance", "yahoo"):
        return requested_source
    sym = symbol.upper().strip()
    if sym.endswith(("USDT", "USDC", "BUSD")) and "=" not in sym and "-" not in sym:
        return "binance"
    return "yahoo"


def _store_quote(sym: str, src: str, quote: dict) -> None:
    now = time.time()
    key = (sym.upper(), src)
    with cache_lock:
        quote_cache[key] = {"ts": now, "data": quote}
        last_good_cache[key] = {"ts": now, "data": quote}


def fetch_tradingview_scan(market: str, tv_to_sym: dict[str, str]) -> dict[str, dict]:
    if not tv_to_sym:
        return {}
    url = f"https://scanner.tradingview.com/{market}/scan"
    payload = json.dumps(
        {
            "symbols": {"tickers": list(tv_to_sym.keys())},
            "columns": ["close", "change", "high", "low", "update_mode"],
        }
    ).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) Chrome/126.0.0.0",
        },
        method="POST",
    )
    out: dict[str, dict] = {}
    with urllib.request.urlopen(req, timeout=8) as resp:
        data = json.loads(resp.read().decode("utf-8"))
        for row in data.get("data", []):
            tv_sym = row.get("s")
            vals = row.get("d", [])
            orig_sym = tv_to_sym.get(tv_sym)
            if not orig_sym or not vals or vals[0] is None:
                continue
            price = float(vals[0])
            chg = round(float(vals[1]), 2) if vals[1] is not None else None
            hi = float(vals[2]) if len(vals) > 2 and vals[2] is not None else None
            lo = float(vals[3]) if len(vals) > 3 and vals[3] is not None else None
            upd_mode = str(vals[4] or "") if len(vals) > 4 else ""
            is_closed = upd_mode in ("end_of_day", "delayed_streaming") or ((orig_sym in ("^BVSP", "WIN=F") or orig_sym.startswith("DI1")) and not (9 <= now_brt().hour < 18))
            q = {
                "symbol": orig_sym,
                "source": "tradingview",
                "price": price,
                "change_pct": chg,
                "high": hi,
                "low": lo,
                "market_closed": is_closed,
            }
            _store_quote(orig_sym, "yahoo", q)
            out[orig_sym] = q
    return out


def fetch_tradingview_crypto(symbols: list[str]) -> dict[str, dict]:
    if not symbols:
        return {}
    tv_to_sym: dict[str, str] = {}
    for sym in symbols:
        s = sym.strip().upper()
        tv_to_sym[f"BINANCE:{s}"] = s
        if s.endswith("USDT"):
            base = s[:-4]
            tv_to_sym[f"COINBASE:{base}USD"] = s
    url = "https://scanner.tradingview.com/crypto/scan"
    payload = json.dumps(
        {
            "symbols": {"tickers": list(tv_to_sym.keys())},
            "columns": ["close", "change", "high", "low"],
        }
    ).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) Chrome/126.0.0.0",
        },
        method="POST",
    )
    out: dict[str, dict] = {}
    with urllib.request.urlopen(req, timeout=8) as resp:
        data = json.loads(resp.read().decode("utf-8"))
        for row in data.get("data", []):
            tv_sym = row.get("s")
            vals = row.get("d", [])
            orig_sym = tv_to_sym.get(tv_sym)
            if not orig_sym or orig_sym in out or not vals or vals[0] is None:
                continue
            q = {
                "symbol": orig_sym,
                "source": "tradingview_crypto",
                "price": float(vals[0]),
                "change_pct": round(float(vals[1]), 2) if vals[1] is not None else None,
                "high": float(vals[2]) if len(vals) > 2 and vals[2] is not None else None,
                "low": float(vals[3]) if len(vals) > 3 and vals[3] is not None else None,
                "market_closed": False,
            }
            _store_quote(orig_sym, "binance", q)
            out[orig_sym] = q
    return out


def fetch_binance_batch(symbols: list[str]) -> dict[str, dict]:
    if not symbols:
        return {}
    clean = [s.strip().upper() for s in symbols]
    out: dict[str, dict] = {}
    try:
        encoded = urllib.parse.quote(json.dumps(clean, separators=(",", ":")))
        url = f"https://api.binance.com/api/v3/ticker/24hr?symbols={encoded}"
        req = urllib.request.Request(url, headers={"User-Agent": "AlertaMercadoZap/7.1"})
        with urllib.request.urlopen(req, timeout=5) as resp:
            rows = json.loads(resp.read().decode("utf-8"))
            for row in rows:
                sym = row["symbol"]
                q = {
                    "symbol": sym,
                    "source": "binance",
                    "price": float(row["lastPrice"]),
                    "change_pct": round(float(row.get("priceChangePercent", 0.0)), 2),
                    "high": float(row.get("highPrice", 0.0)),
                    "low": float(row.get("lowPrice", 0.0)),
                    "market_closed": False,
                }
                _store_quote(sym, "binance", q)
                out[sym] = q
    except Exception:
        pass
    missing = [s for s in clean if s not in out]
    if missing:
        try:
            tv_res = fetch_tradingview_crypto(missing)
            out.update(tv_res)
        except Exception:
            pass
    return out


def _fetch_yahoo_single(sym: str) -> dict:
    yahoo_sym = YAHOO_FUTURES_FALLBACK.get(sym, sym)
    hosts = ["query1.finance.yahoo.com", "query2.finance.yahoo.com"]
    last_err = None
    for attempt in range(3):
        host = hosts[attempt % len(hosts)]
        url = (
            f"https://{host}/v8/finance/chart/"
            f"{urllib.parse.quote(yahoo_sym)}?interval=1m&range=1d"
        )
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": (
                    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
                ),
                "Accept": "application/json",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=8) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                result = data["chart"]["result"][0]
                meta = result.get("meta", {})
                price = meta.get("regularMarketPrice")
                if price is None:
                    closes = (
                        result.get("indicators", {})
                        .get("quote", [{}])[0]
                        .get("close", [])
                    )
                    for c in reversed(closes):
                        if c is not None:
                            price = c
                            break
                if price is None:
                    raise ValueError(f"Preco indisponivel para {yahoo_sym}")
                price = float(price)
                prev = meta.get("chartPreviousClose") or meta.get("previousClose")
                change_pct = (
                    round((price - float(prev)) / float(prev) * 100.0, 2)
                    if prev
                    else None
                )
                return {
                    "symbol": sym,
                    "source": "yahoo",
                    "price": price,
                    "change_pct": change_pct,
                    "high": float(meta["regularMarketDayHigh"])
                    if meta.get("regularMarketDayHigh")
                    else None,
                    "low": float(meta["regularMarketDayLow"])
                    if meta.get("regularMarketDayLow")
                    else None,
                }
        except urllib.error.HTTPError as exc:
            last_err = exc
            if exc.code == 429:
                time.sleep(0.5 * (attempt + 1))
                continue
            time.sleep(0.2)
        except Exception as exc:
            last_err = exc
            time.sleep(0.2)
    raise RuntimeError(f"Yahoo falhou para {sym}: {last_err}")


def fetch_quote(symbol: str, source: str = "auto", use_cache: bool = True) -> dict:
    sym = symbol.strip().upper()
    src = detect_source(sym, source)
    cache_key = (sym, src)
    now = time.time()

    if use_cache:
        with cache_lock:
            cached = quote_cache.get(cache_key)
            if cached and (now - cached["ts"]) < QUOTE_TTL_SEC:
                return cached["data"]

    if src == "binance":
        res = fetch_binance_batch([sym])
        if sym in res:
            return res[sym]
        raise RuntimeError(f"Cripto indisponivel para {sym}")

    if sym in TV_FOREX_MAP:
        try:
            res = fetch_tradingview_scan("forex", {TV_FOREX_MAP[sym]: sym})
            if sym in res:
                return res[sym]
        except Exception:
            pass
    elif sym in TV_GLOBAL_MAP or ":" in sym:
        try:
            tv_tick = TV_GLOBAL_MAP.get(sym, sym)
            res = fetch_tradingview_scan("global", {tv_tick: sym})
            if sym in res:
                return res[sym]
        except Exception:
            pass

    quote = _fetch_yahoo_single(sym)
    _store_quote(sym, src, quote)
    return quote


def fetch_price(symbol: str, source: str = "auto") -> float:
    return fetch_quote(symbol, source, use_cache=False)["price"]


def refresh_watchlist_cache() -> list[dict]:
    with db_lock:
        conn = get_conn()
        try:
            items = [
                dict(r)
                for r in conn.execute(
                    "SELECT id, symbol, label, category, source, sort_order, pinned FROM watchlist ORDER BY sort_order ASC, id ASC"
                ).fetchall()
            ]
        finally:
            conn.close()

    binance_syms = [
        i["symbol"].upper()
        for i in items
        if detect_source(i["symbol"], i["source"]) == "binance"
    ]
    tv_forex_needed = {
        TV_FOREX_MAP[i["symbol"].upper()]: i["symbol"].upper()
        for i in items
        if i["symbol"].upper() in TV_FOREX_MAP
    }
    tv_global_needed = {
        (TV_GLOBAL_MAP[i["symbol"].upper()] if i["symbol"].upper() in TV_GLOBAL_MAP else i["symbol"].upper()): i["symbol"].upper()
        for i in items
        if i["symbol"].upper() in TV_GLOBAL_MAP or ":" in i["symbol"]
    }

    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        futs = []
        if binance_syms:
            futs.append(pool.submit(fetch_binance_batch, binance_syms))
        if tv_forex_needed:
            futs.append(pool.submit(fetch_tradingview_scan, "forex", tv_forex_needed))
        if tv_global_needed:
            futs.append(pool.submit(fetch_tradingview_scan, "global", tv_global_needed))
        for f in futs:
            try:
                f.result()
            except Exception:
                pass

    now = time.time()
    custom_items = []
    with cache_lock:
        for i in items:
            sym = i["symbol"].upper()
            src = detect_source(sym, i["source"])
            entry = quote_cache.get((sym, src))
            if not entry or (now - entry["ts"]) >= QUOTE_TTL_SEC:
                if src != "binance":
                    custom_items.append(i)

    if custom_items:
        # Fallback especifico para WIN=F -> BMFBOVESPA:IND1! e USDBRL=X -> AwesomeAPI antes do Yahoo
        remaining_custom = []
        for it in custom_items:
            s_up = it["symbol"].upper()
            if s_up == "WIN=F":
                try:
                    res = fetch_tradingview_scan("global", {"BMFBOVESPA:IND1!": "WIN=F"})
                    if "WIN=F" in res:
                        continue
                except Exception:
                    pass
            elif s_up == "USDBRL=X":
                q_aw = fetch_awesomeapi_usdbrl()
                if q_aw:
                    continue
            else:
                remaining_custom.append(it)
        if remaining_custom:
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                def _load_custom(idx_item: tuple[int, dict]) -> None:
                    idx, item = idx_item
                    time.sleep((idx % 2) * 0.2)
                    try:
                        q = _fetch_yahoo_single(item["symbol"].upper())
                        _store_quote(item["symbol"].upper(), "yahoo", q)
                    except Exception:
                        pass
                list(pool.map(_load_custom, enumerate(remaining_custom)))

    results = []
    with cache_lock:
        for item in items:
            src = detect_source(item["symbol"], item["source"])
            key = (item["symbol"].upper(), src)
            entry = quote_cache.get(key) or last_good_cache.get(key)
            if entry:
                results.append({**item, **entry["data"], "ok": True})
            else:
                results.append(
                    {
                        **item,
                        "price": None,
                        "change_pct": None,
                        "high": None,
                        "low": None,
                        "ok": False,
                    }
                )
    return results


def fetch_watchlist_quotes() -> list[dict]:
    with db_lock:
        conn = get_conn()
        try:
            items = [
                dict(r)
                for r in conn.execute(
                    "SELECT id, symbol, label, category, source, sort_order, pinned FROM watchlist ORDER BY sort_order ASC, id ASC"
                ).fetchall()
            ]
        finally:
            conn.close()

    now = time.time()
    all_fresh = True
    with cache_lock:
        for item in items:
            src = detect_source(item["symbol"], item["source"])
            entry = quote_cache.get((item["symbol"].upper(), src))
            if not entry or (now - entry["ts"]) >= QUOTE_TTL_SEC:
                all_fresh = False
                break

    if all_fresh:
        with cache_lock:
            return [
                {
                    **item,
                    **quote_cache[
                        (item["symbol"].upper(), detect_source(item["symbol"], item["source"]))
                    ]["data"],
                    "ok": True,
                }
                for item in items
            ]

    return refresh_watchlist_cache()


def _parse_rss_feed(feed: dict) -> list[dict]:
    items = []
    req = urllib.request.Request(
        feed["url"],
        headers={"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AlertaMercadoZap/5.2"},
    )
    with urllib.request.urlopen(req, timeout=8) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)

    for elem in root.findall(".//item")[:14]:
        raw_title = (elem.findtext("title") or "").strip()
        link = (elem.findtext("link") or "").strip()
        pub = (elem.findtext("pubDate") or "").strip()
        ts = 0.0
        hm = "Recente"
        if pub:
            try:
                dt = email.utils.parsedate_to_datetime(pub)
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=timezone.utc)
                dt_brt = dt.astimezone(BRT_TZ)
                ts = dt_brt.timestamp()
                hm = dt_brt.strftime("%H:%M")
            except Exception:
                ts = 0.0
        if raw_title and link:
            items.append(
                {
                    "title_orig": raw_title,
                    "title": raw_title,
                    "lang": feed.get("lang", "auto"),
                    "link": link,
                    "source": feed["name"],
                    "category": feed["category"],
                    "time_hm": hm,
                    "published": pub[:22] if pub else "Recente",
                    "ts": ts,
                    "hash": hashlib.md5(f"{raw_title}|{link}".encode()).hexdigest(),
                }
            )
    return items


def fetch_all_news(force: bool = False) -> list[dict]:
    now = time.time()
    with news_lock:
        if not force and news_cache["items"] and (now - news_cache["ts"]) < NEWS_TTL_SEC:
            return news_cache["items"]

    collected: list[dict] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        def _safe_parse(f: dict) -> list[dict]:
            try:
                return _parse_rss_feed(f)
            except Exception:
                return []
        for batch in pool.map(_safe_parse, NEWS_FEEDS):
            collected.extend(batch)

    seen = set()
    deduped = []
    for item in sorted(collected, key=lambda x: x["ts"], reverse=True):
        key = item["title_orig"].lower()[:65]
        if key not in seen:
            seen.add(key)
            deduped.append(item)

    deduped = deduped[:84]

    # Traduz em lote manchetes estrangeiras para Portugues (com cache persistente em SQLite)
    foreign_idx = [i for i, it in enumerate(deduped) if it.get("lang") != "pt"]
    if foreign_idx:
        translated_list = translate_batch_to_pt(
            [deduped[i]["title_orig"] for i in foreign_idx], "auto"
        )
        for idx, pt_title in zip(foreign_idx, translated_list):
            deduped[idx]["title"] = pt_title

    with news_lock:
        news_cache["ts"] = now
        news_cache["items"] = deduped
    return deduped


def build_market_briefing(kind: str | None = None) -> dict:
    now = now_brt()
    hour = now.hour
    if not kind:
        if 7 <= hour < 12:
            kind = "abertura"
        elif 12 <= hour < 17:
            kind = "meio"
        else:
            kind = "fechamento"

    titles = {
        "abertura": "Resumo de abertura",
        "meio": "Resumo de meio de pregao",
        "fechamento": "Resumo de fechamento",
    }
    heading = titles.get(kind, "Resumo do dia")

    quotes = {q["symbol"]: q for q in fetch_watchlist_quotes() if q.get("ok")}
    picks = [
        ("DX-Y.NYB", "DXY"),
        ("EURUSD=X", "EUR/USD"),
        ("USDBRL=X", "USD/BRL"),
        ("^GSPC", "S&P 500 Fut"),
        ("NQ=F", "Nasdaq Fut"),
        ("^BVSP", "IBOV Fut"),
        ("GC=F", "Ouro Fut"),
        ("CL=F", "WTI Fut"),
        ("BTCUSDT", "BTC"),
    ]
    parts = []
    for sym, name in picks:
        q = quotes.get(sym)
        if q and q.get("price") is not None:
            chg = q.get("change_pct")
            chg_s = f" ({chg:+.2f}%)" if chg is not None else ""
            parts.append(f"{name} {format_price(q['price'])}{chg_s}")

    news = fetch_all_news(force=False)[:4]
    headline_str = ", ".join(n["title"].split(" - ")[0] for n in news[:2])
    summary_line = f"{heading} — {headline_str}" if headline_str else f"{heading} — Panorama em tempo real"

    zap_text = (
        f"*{heading.upper()}* ({now.strftime('%d/%m/%Y %H:%M')} BRT)\n\n"
        f"*Cotações Agora:*\n" + "\n".join(f"- {p}" for p in parts) + "\n\n"
        f"*Principais Drivers:*\n" + "\n".join(f"- [{n['source']}] {n['title']}" for n in news)
    )
    return {
        "kind": kind,
        "date_str": now.strftime("%d/%m/%Y"),
        "heading": heading,
        "summary_line": summary_line,
        "tickers": parts,
        "highlights": news,
        "zap_text": zap_text,
    }


def fetch_economic_calendar(force: bool = False) -> list[dict]:
    now = time.time()
    with cal_lock:
        if not force and cal_cache["items"] and (now - cal_cache["ts"]) < CAL_TTL_SEC:
            return cal_cache["items"]

    req = urllib.request.Request(
        "https://nfs.faireconomy.media/ff_calendar_thisweek.json",
        headers={"User-Agent": "Mozilla/5.0 AlertaMercadoZap/5.2"},
    )
    items = []
    today_str = now_brt().strftime("%d/%m")
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            raw = json.loads(resp.read().decode("utf-8"))
        for idx, ev in enumerate(raw):
            date_str = ev.get("date", "")
            dt_brt_str = date_str
            hm_str = "--:--"
            day_str = ""
            ts = 0.0
            try:
                dt = datetime.fromisoformat(date_str)
                dt_brt = dt.astimezone(BRT_TZ)
                ts = dt_brt.timestamp()
                dt_brt_str = dt_brt.strftime("%d/%m %H:%M")
                hm_str = dt_brt.strftime("%H:%M")
                day_str = dt_brt.strftime("%d/%m")
            except Exception:
                pass
            raw_ev_title = ev.get("title", "")
            items.append(
                {
                    "id": hashlib.md5(f"{idx}|{raw_ev_title}|{date_str}".encode()).hexdigest()[:12],
                    "title_orig": raw_ev_title,
                    "title": raw_ev_title,
                    "country": (ev.get("country") or "").upper(),
                    "impact": ev.get("impact", "Low"),
                    "actual": ev.get("actual") or "-",
                    "forecast": ev.get("forecast") or "-",
                    "previous": ev.get("previous") or "-",
                    "time_brt": dt_brt_str,
                    "time_hm": hm_str,
                    "is_today": day_str == today_str,
                    "ts": ts,
                }
            )
    except Exception:
        pass

    if items:
        pts = translate_batch_to_pt([e["title_orig"] for e in items], "en")
        for e, pt in zip(items, pts):
            e["title"] = pt

    with cal_lock:
        if items:
            cal_cache["ts"] = now
            cal_cache["items"] = items
        return cal_cache["items"]


def check_calendar_alerts() -> dict:
    cfg = get_config()
    if not cfg["cal_alert_high"] or not cfg["phone"] or not cfg["apikey"]:
        return {"checked": 0, "sent": 0}

    allowed = {c.strip().upper() for c in cfg["cal_currencies"].split(",") if c.strip()}
    events = fetch_economic_calendar(force=False)
    now_ts = time.time()
    sent = 0

    for ev in events:
        if ev["impact"] != "High" or ev["country"] not in allowed:
            continue
        diff = ev["ts"] - now_ts
        if 0 < diff <= 960:
            with db_lock:
                conn = get_conn()
                try:
                    already = conn.execute(
                        "SELECT 1 FROM sent_events WHERE key = ?", (ev["id"],)
                    ).fetchone()
                finally:
                    conn.close()
            if already:
                continue

            mins = max(1, int(diff // 60))
            msg = (
                f"AGENDA DO DIA (ALTO IMPACTO)\n"
                f"Moeda: {ev['country']} | Em ~{mins} min ({ev['time_brt']} BRT)\n"
                f"Evento: {ev['title']}\n"
                f"Previsto: {ev['forecast']} | Anterior: {ev['previous']}"
            )
            ok, _ = send_whatsapp(cfg["phone"], cfg["apikey"], msg)
            if ok:
                sent += 1
                with db_lock:
                    conn = get_conn()
                    try:
                        conn.execute(
                            "INSERT OR IGNORE INTO sent_events (key, sent_at) VALUES (?, ?)",
                            (ev["id"], local_now_str()),
                        )
                        conn.commit()
                    finally:
                        conn.close()
                add_log("INFO", f"Zap Calendario ({ev['country']}): {ev['title']}")
    return {"checked": len(events), "sent": sent}


def check_news_alerts(force_refresh: bool = False) -> dict:
    cfg = get_config()
    with db_lock:
        conn = get_conn()
        try:
            keywords = [
                dict(r)
                for r in conn.execute(
                    "SELECT * FROM news_alerts WHERE active = 1"
                ).fetchall()
            ]
        finally:
            conn.close()

    if not keywords:
        return {"checked": 0, "sent": 0}

    news_items = fetch_all_news(force=force_refresh)
    sent_count = 0

    for item in news_items[:30]:
        haystack = f"{item['title']} {item.get('title_orig', '')}".lower()
        matched_kw = None
        for kw in keywords:
            if kw["keyword"].lower() in haystack:
                matched_kw = kw["keyword"]
                break
        if not matched_kw:
            continue

        with db_lock:
            conn = get_conn()
            try:
                already = conn.execute(
                    "SELECT 1 FROM sent_news WHERE hash = ?", (item["hash"],)
                ).fetchone()
            finally:
                conn.close()

        if already:
            continue

        msg = (
            f"ALERTA DE NOTICIA ({matched_kw.upper()})\n"
            f"Fonte: {item['source']} [{item['category']}]\n"
            f"{item['title']}\n"
            f"{item['link']}"
        )
        ok, resp_msg = send_whatsapp(cfg["phone"], cfg["apikey"], msg)
        if ok:
            sent_count += 1
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute(
                        "INSERT OR IGNORE INTO sent_news (hash, title, sent_at) VALUES (?, ?, ?)",
                        (item["hash"], item["title"][:200], local_now_str()),
                    )
                    conn.execute(
                        "DELETE FROM sent_news WHERE rowid NOT IN (SELECT rowid FROM sent_news ORDER BY rowid DESC LIMIT 300)"
                    )
                    conn.commit()
                finally:
                    conn.close()
            add_log("INFO", f"Zap Noticia ({matched_kw}): {item['title'][:80]}")
        else:
            add_log("ERROR", f"Falha Zap Noticia: {resp_msg}")

    return {"checked": len(news_items), "sent": sent_count}


def send_whatsapp(phone: str, apikey: str, message: str) -> tuple[bool, str]:
    clean_phone = re.sub(r"\D", "", phone or "")
    clean_key = (apikey or "").strip()
    if not clean_phone or not clean_key:
        return False, "Telefone ou API Key do CallMeBot nao configurados."

    params = urllib.parse.urlencode(
        {"phone": clean_phone, "text": message, "apikey": clean_key}
    )
    url = f"https://api.callmebot.com/whatsapp.php?{params}"
    req = urllib.request.Request(url, headers={"User-Agent": "AlertaMercadoZap/5.2"})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            body = resp.read().decode("utf-8", errors="replace").strip()
            if resp.status == 200 and "error" not in body.lower():
                return True, body or "Mensagem enviada com sucesso."
            return False, f"CallMeBot HTTP {resp.status}: {body[:200]}"
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")[:200]
        return False, f"Erro HTTP {exc.code}: {body}"
    except Exception as exc:
        return False, f"Falha de conexao: {exc}"


def format_price(val: float) -> str:
    if val >= 1000:
        return f"{val:,.2f}"
    if val >= 10:
        return f"{val:.3f}"
    return f"{val:.5f}"


def run_check_cycle() -> dict:
    cfg = get_config()
    with db_lock:
        conn = get_conn()
        try:
            active_alerts = [
                dict(r)
                for r in conn.execute(
                    "SELECT * FROM alerts WHERE active = 1 ORDER BY id DESC"
                ).fetchall()
            ]
        finally:
            conn.close()

    if not active_alerts:
        return {"checked": 0, "triggered": 0}

    cache: dict[tuple[str, str], float] = {}
    errors: dict[tuple[str, str], str] = {}
    triggered_count = 0
    now_ts = time.time()
    now_str = local_now_str()

    for alert in active_alerts:
        key = (alert["symbol"], alert["source"])
        if key not in cache and key not in errors:
            try:
                cache[key] = fetch_price(alert["symbol"], alert["source"])
            except Exception as exc:
                errors[key] = str(exc)
                add_log("WARN", f"Erro ao consultar {alert['symbol']}: {exc}")

        if key in errors:
            continue

        price = cache[key]
        cond = alert["condition"]
        target = float(alert["target_price"])
        hit = (cond == ">=" and price >= target) or (cond == "<=" and price <= target)

        update_fields = {"last_price": price, "last_checked": now_str}

        if hit:
            cooldown_sec = max(1, int(alert["cooldown_min"] or 15)) * 60
            last_sent = float(alert["last_notified_ts"] or 0)
            can_notify = (
                alert["mode"] == "once" or (now_ts - last_sent) >= cooldown_sec
            )
            if can_notify:
                arrow = "SUBIU ACIMA" if cond == ">=" else "CAIU ABAIXO"
                msg = (
                    f"ALERTA DE MERCADO\n"
                    f"Ativo: {alert['label']} ({alert['symbol']})\n"
                    f"Preco Atual: {format_price(price)}\n"
                    f"Alvo: {cond} {format_price(target)} ({arrow})\n"
                    f"Hora: {now_str}"
                )
                if alert.get("notes"):
                    msg += f"\nNota: {alert['notes']}"

                ok, resp_msg = send_whatsapp(cfg["phone"], cfg["apikey"], msg)
                if ok:
                    triggered_count += 1
                    update_fields["triggered_at"] = now_str
                    update_fields["last_notified_ts"] = now_ts
                    if alert["mode"] == "once":
                        update_fields["active"] = 0
                    add_log(
                        "INFO",
                        f"Zap enviado: {alert['symbol']} @ {format_price(price)} ({cond} {format_price(target)}).",
                    )
                else:
                    add_log(
                        "ERROR",
                        f"Falha ao enviar Zap ({alert['symbol']}): {resp_msg}",
                    )

        with db_lock:
            conn = get_conn()
            try:
                cols = ", ".join(f"{k} = ?" for k in update_fields)
                vals = list(update_fields.values()) + [alert["id"]]
                conn.execute(f"UPDATE alerts SET {cols} WHERE id = ?", vals)
                conn.commit()
            finally:
                conn.close()

    return {"checked": len(active_alerts), "triggered": triggered_count}


def monitor_loop() -> None:
    add_log("INFO", f"Monitor de precos {APP_VERSION} iniciado.")
    while True:
        try:
            run_check_cycle()
            check_calendar_alerts()
        except Exception as exc:
            add_log("ERROR", f"Erro no ciclo de monitoramento: {exc}")
        cfg = get_config()
        wait_sec = max(15, cfg["interval_sec"])
        check_event.wait(timeout=wait_sec)
        check_event.clear()


def watchlist_warmer_loop() -> None:
    while True:
        try:
            refresh_watchlist_cache()
        except Exception:
            pass
        time.sleep(2)


def calendar_warmer_loop() -> None:
    while True:
        try:
            fetch_economic_calendar(force=False)
        except Exception:
            pass
        time.sleep(300)


def news_and_briefing_loop() -> None:
    while True:
        try:
            check_news_alerts(force_refresh=True)
            cfg = get_config()
            if cfg["phone"] and cfg["apikey"]:
                now = now_brt()
                today = now.strftime("%Y-%m-%d")
                slots = [
                    ("open", 9, 5, cfg["briefing_open"], "abertura"),
                    ("mid", 13, 30, cfg["briefing_mid"], "meio"),
                    ("close", 18, 10, cfg["briefing_close"], "fechamento"),
                ]
                for slot_name, hh, mm, enabled, kind in slots:
                    if not enabled:
                        continue
                    if now.hour == hh and mm <= now.minute <= mm + 5:
                        ev_key = f"briefing_{slot_name}_{today}"
                        with db_lock:
                            conn = get_conn()
                            try:
                                seen = conn.execute(
                                    "SELECT 1 FROM sent_events WHERE key = ?", (ev_key,)
                                ).fetchone()
                            finally:
                                conn.close()
                        if not seen:
                            b = build_market_briefing(kind)
                            ok, _ = send_whatsapp(cfg["phone"], cfg["apikey"], b["zap_text"])
                            if ok:
                                with db_lock:
                                    conn = get_conn()
                                    try:
                                        conn.execute(
                                            "INSERT OR IGNORE INTO sent_events (key, sent_at) VALUES (?, ?)",
                                            (ev_key, local_now_str()),
                                        )
                                        conn.commit()
                                    finally:
                                        conn.close()
                                add_log("INFO", f"Robo enviou {b['heading']} no WhatsApp.")
        except Exception:
            pass
        time.sleep(120)


class AppHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args) -> None:
        return

    def _is_authorized(self) -> bool:
        if not ACCESS_PIN:
            return True
        pin_hdr = (self.headers.get("X-App-Pin") or "").strip()
        if pin_hdr == ACCESS_PIN:
            return True
        cookie_hdr = self.headers.get("Cookie") or ""
        for part in cookie_hdr.split(";"):
            k, _, v = part.strip().partition("=")
            if k == "amz_pin" and v.strip() == ACCESS_PIN:
                return True
        return False

    def _send_bytes(self, code: int, ctype: str, data: bytes, extra_headers: dict | None = None) -> None:
        try:
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            if extra_headers:
                for k, v in extra_headers.items():
                    self.send_header(k, v)
            self.end_headers()
            self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass

    def _send_json(self, code: int, payload: dict) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        try:
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass

    def _read_json(self) -> dict:
        length = int(self.headers.get("Content-Length", "0") or "0")
        if length <= 0:
            return {}
        return json.loads(self.rfile.read(length).decode("utf-8"))

    def do_GET(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path

        if path == "/health":
            self._send_json(200, {"ok": True, "version": APP_VERSION, "time": local_now_str()})
            return

        if path == "/manifest.json":
            manifest = {
                "name": "Alerta Mercado Zap",
                "short_name": "MercadoZap",
                "description": "Terminal de cotacoes em tempo real, noticias traduzidas, agenda economica e alertas no WhatsApp.",
                "start_url": "/",
                "scope": "/",
                "display": "standalone",
                "orientation": "portrait-primary",
                "background_color": "#0b0e14",
                "theme_color": "#0b0e14",
                "icons": [
                    {
                        "src": "/icon.svg",
                        "sizes": "any",
                        "type": "image/svg+xml",
                        "purpose": "any maskable",
                    }
                ],
            }
            self._send_bytes(
                200,
                "application/manifest+json; charset=utf-8",
                json.dumps(manifest, ensure_ascii=False).encode("utf-8"),
                {"Cache-Control": "no-cache"},
            )
            return

        if path == "/icon.svg":
            svg = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512">
  <defs>
    <linearGradient id="bg" x1="0" y1="0" x2="1" y2="1">
      <stop offset="0%" stop-color="#0f172a"/>
      <stop offset="100%" stop-color="#0b0e14"/>
    </linearGradient>
    <linearGradient id="line" x1="0" y1="1" x2="1" y2="0">
      <stop offset="0%" stop-color="#2962ff"/>
      <stop offset="55%" stop-color="#38bdf8"/>
      <stop offset="100%" stop-color="#0ecb81"/>
    </linearGradient>
  </defs>
  <rect width="512" height="512" rx="112" fill="url(#bg)"/>
  <rect x="18" y="18" width="476" height="476" rx="98" fill="none" stroke="#1e293b" stroke-width="6"/>
  <path d="M76 346 L168 258 L236 302 L344 166 L436 124" fill="none" stroke="url(#line)" stroke-width="28" stroke-linecap="round" stroke-linejoin="round"/>
  <circle cx="436" cy="124" r="22" fill="#0ecb81"/>
  <path d="M274 252 L226 322 H268 L244 394 L318 308 H274 Z" fill="#f0b90b"/>
</svg>""".encode("utf-8")
            self._send_bytes(200, "image/svg+xml; charset=utf-8", svg, {"Cache-Control": "public, max-age=86400"})
            return

        if path == "/sw.js":
            sw = """const CACHE_NAME = 'amz-shell-v6-0';
self.addEventListener('install', (event) => {
  self.skipWaiting();
  event.waitUntil(
    caches.open(CACHE_NAME).then((cache) => cache.addAll(['/', '/manifest.json', '/icon.svg']).catch(() => {}))
  );
});
self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys().then((keys) => Promise.all(keys.filter((k) => k !== CACHE_NAME).map((k) => caches.delete(k)))).then(() => self.clients.claim())
  );
});
self.addEventListener('fetch', (event) => {
  const url = new URL(event.request.url);
  if (url.pathname.startsWith('/api/')) return;
  event.respondWith(
    fetch(event.request).catch(() => caches.match(event.request))
  );
});
self.addEventListener('notificationclick', (event) => {
  event.notification.close();
  event.waitUntil(clients.openWindow('/'));
});
""".encode("utf-8")
            self._send_bytes(200, "application/javascript; charset=utf-8", sw, {"Cache-Control": "no-cache"})
            return

        if path == "/" or path == "/index.html":
            index_file = STATIC_DIR / "index.html"
            if not index_file.exists():
                self._send_json(404, {"error": "index.html nao encontrado"})
                return
            data = index_file.read_bytes()
            self._send_bytes(200, "text/html; charset=utf-8", data, {"Cache-Control": "no-cache"})
            return

        if path.startswith("/api/") and not self._is_authorized():
            self._send_json(401, {"error": "PIN de acesso necessario", "auth_required": True})
            return

        if path == "/api/status":
            cfg = get_config()
            with db_lock:
                conn = get_conn()
                try:
                    alerts = [
                        dict(r)
                        for r in conn.execute(
                            "SELECT * FROM alerts ORDER BY active DESC, id DESC"
                        ).fetchall()
                    ]
                    news_alerts = [
                        dict(r)
                        for r in conn.execute(
                            "SELECT * FROM news_alerts ORDER BY id DESC"
                        ).fetchall()
                    ]
                    logs = [
                        dict(r)
                        for r in conn.execute(
                            "SELECT * FROM logs ORDER BY id DESC LIMIT 35"
                        ).fetchall()
                    ]
                finally:
                    conn.close()
            lan_ip = get_local_ip()
            self._send_json(
                200,
                {
                    "version": APP_VERSION,
                    "config": cfg,
                    "alerts": alerts,
                    "news_alerts": news_alerts,
                    "logs": logs,
                    "server_time": local_now_str(),
                    "mobile_url": f"http://{lan_ip}:{PORT}",
                },
            )
            return

        if path == "/api/catalog":
            self._send_json(200, {
                "catalog": [
                    {"symbol": s, "label": l, "category": c, "source": src_n}
                    for s, l, c, src_n in DEFAULT_WATCHLIST
                ]
            })
            return

        if path == "/api/watchlist":
            items = fetch_watchlist_quotes()
            self._send_json(200, {"items": items, "updated_at": local_now_str()})
            return

        if path == "/api/news":
            items = fetch_all_news(force=False)
            briefing = build_market_briefing()
            self._send_json(
                200,
                {"items": items, "briefing": briefing, "updated_at": local_now_str()},
            )
            return

        if path == "/api/calendar":
            events = fetch_economic_calendar(force=False)
            self._send_json(200, {"events": events, "updated_at": local_now_str()})
            return

        if path == "/api/backup":
            cfg = get_config()
            with db_lock:
                conn = get_conn()
                try:
                    alerts = [dict(r) for r in conn.execute("SELECT symbol, label, source, condition, target_price, mode, cooldown_min, active, notes FROM alerts").fetchall()]
                    watchlist = [dict(r) for r in conn.execute("SELECT symbol, label, category, source FROM watchlist").fetchall()]
                    news_alerts = [dict(r) for r in conn.execute("SELECT keyword, active, created_at FROM news_alerts").fetchall()]
                finally:
                    conn.close()
            self._send_json(200, {
                "version": APP_VERSION,
                "exported_at": local_now_str(),
                "config": cfg,
                "alerts": alerts,
                "watchlist": watchlist,
                "news_alerts": news_alerts,
            })
            return

        if path == "/api/price":
            qs = urllib.parse.parse_qs(parsed.query)
            symbol = (qs.get("symbol", [""])[0]).strip().upper()
            source = (qs.get("source", ["auto"])[0]).strip().lower()
            if not symbol:
                self._send_json(400, {"error": "Informe o parametro symbol."})
                return
            try:
                q = fetch_quote(symbol, source, use_cache=False)
                self._send_json(200, q)
            except Exception as exc:
                self._send_json(502, {"error": f"Nao foi possivel buscar {symbol}: {exc}"})
            return

        self._send_json(404, {"error": "Rota nao encontrada"})

    def do_POST(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path

        if path == "/api/update-zip":
            if not self._is_authorized():
                self._send_json(401, {"error": "PIN de acesso necessario", "auth_required": True})
                return
            try:
                length = int(self.headers.get("Content-Length", "0") or "0")
                if length <= 0 or length > 25 * 1024 * 1024:
                    self._send_json(400, {"error": "Arquivo zip invalido ou muito grande."})
                    return
                raw_zip = self.rfile.read(length)
                bio = io.BytesIO(raw_zip)
                if not zipfile.is_zipfile(bio):
                    self._send_json(400, {"error": "O arquivo enviado nao e um .zip valido."})
                    return
                bio.seek(0)
                if DB_PATH.exists():
                    shutil.copy2(DB_PATH, DB_PATH.with_suffix(".db.bak"))
                with zipfile.ZipFile(bio, "r") as zf:
                    names = zf.namelist()
                    has_prefix = any(n.startswith("alerta_mercado_zap/") for n in names)
                    target_root = BASE_DIR.parent if has_prefix else BASE_DIR
                    for member in zf.infolist():
                        if member.is_dir():
                            continue
                        rel = Path(member.filename)
                        if rel.is_absolute() or ".." in rel.parts:
                            continue
                        dest = (target_root / rel).resolve()
                        if not str(dest).startswith(str(target_root.resolve())):
                            continue
                        if dest.name.startswith("alerts.db"):
                            continue
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        with zf.open(member, "r") as src_f, open(dest, "wb") as dst_f:
                            shutil.copyfileobj(src_f, dst_f)
                        if dest.suffix == ".sh":
                            os.chmod(dest, 0o755)
                add_log("INFO", "App atualizado via upload .zip! Reiniciando servidor...")
                self._send_json(200, {"ok": True, "message": "Atualizado! Reiniciando em 1s..."})
                def _restart():
                    time.sleep(0.8)
                    os.execv(sys.executable, [sys.executable, str(Path(__file__).resolve())])
                threading.Thread(target=_restart, daemon=True).start()
            except Exception as exc:
                self._send_json(500, {"error": f"Falha ao atualizar: {exc}"})
            return

        try:
            body = self._read_json()
        except Exception:
            self._send_json(400, {"error": "JSON invalido"})
            return

        if path == "/api/auth":
            pin = str(body.get("pin") or "").strip()
            if not ACCESS_PIN or pin == ACCESS_PIN:
                raw = json.dumps({"ok": True}).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                if ACCESS_PIN:
                    self.send_header("Set-Cookie", f"amz_pin={ACCESS_PIN}; Path=/; Max-Age=2592000; SameSite=Lax")
                self.end_headers()
                self.wfile.write(raw)
                return
            self._send_json(401, {"ok": False, "error": "PIN incorreto"})
            return

        if path.startswith("/api/") and not self._is_authorized():
            self._send_json(401, {"error": "PIN de acesso necessario", "auth_required": True})
            return

        if path == "/api/restore":
            try:
                if isinstance(body.get("config"), dict):
                    save_config(body["config"])
                with db_lock:
                    conn = get_conn()
                    try:
                        for w in body.get("watchlist", []):
                            conn.execute(
                                "INSERT OR IGNORE INTO watchlist (symbol, label, category, source) VALUES (?, ?, ?, ?)",
                                (w["symbol"], w["label"], w.get("category", "Outros"), w.get("source", "auto")),
                            )
                        for n in body.get("news_alerts", []):
                            conn.execute(
                                "INSERT OR IGNORE INTO news_alerts (keyword, active, created_at) VALUES (?, ?, ?)",
                                (n["keyword"], int(n.get("active", 1)), n.get("created_at", local_now_str())),
                            )
                        for a in body.get("alerts", []):
                            conn.execute(
                                """INSERT INTO alerts (symbol, label, source, condition, target_price, mode, cooldown_min, active, notes)
                                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                                (a["symbol"], a["label"], a.get("source", "auto"), a["condition"], float(a["target_price"]),
                                 a.get("mode", "once"), int(a.get("cooldown_min", 15)), int(a.get("active", 1)), a.get("notes", "")),
                            )
                        conn.commit()
                    finally:
                        conn.close()
                check_event.set()
                add_log("INFO", "Backup SaaS restaurado com sucesso.")
                self._send_json(200, {"ok": True})
            except Exception as exc:
                self._send_json(400, {"error": f"Falha ao restaurar backup: {exc}"})
            return

        if path == "/api/config":
            cfg = save_config(body)
            add_log("INFO", "Configuracoes atualizadas.")
            self._send_json(200, {"ok": True, "config": cfg})
            return

        if path == "/api/test-whatsapp":
            cfg = get_config()
            phone = body.get("phone") or cfg["phone"]
            apikey = body.get("apikey") or cfg["apikey"]
            ok, msg = send_whatsapp(
                phone, apikey, f"Teste Alerta Mercado Zap {APP_VERSION} OK! ({local_now_str()})"
            )
            add_log("INFO" if ok else "ERROR", f"Teste Zap: {msg}")
            self._send_json(200 if ok else 400, {"ok": ok, "message": msg})
            return

        if path == "/api/send-briefing":
            cfg = get_config()
            kind = body.get("kind")
            b = build_market_briefing(kind)
            ok, msg = send_whatsapp(cfg["phone"], cfg["apikey"], b["zap_text"])
            add_log("INFO" if ok else "ERROR", f"Envio manual {b['heading']}: {msg}")
            self._send_json(200 if ok else 400, {"ok": ok, "message": msg, "briefing": b})
            return

        if path == "/api/watchlist":
            symbol = (body.get("symbol") or "").strip().upper()
            label = (body.get("label") or symbol).strip()
            category = (body.get("category") or "Outros").strip()
            source = detect_source(symbol, (body.get("source") or "auto").lower())
            if not symbol:
                self._send_json(400, {"error": "Informe o simbolo do ativo."})
                return
            with db_lock:
                conn = get_conn()
                try:
                    max_ord = conn.execute("SELECT COALESCE(MAX(sort_order), 0) FROM watchlist").fetchone()[0]
                    conn.execute(
                        "INSERT OR IGNORE INTO watchlist (symbol, label, category, source, sort_order, pinned) VALUES (?, ?, ?, ?, ?, 0)",
                        (symbol, label, category, source, max_ord + 1),
                    )
                    conn.commit()
                finally:
                    conn.close()
            add_log("INFO", f"Ativo {symbol} adicionado ao painel.")
            self._send_json(201, {"ok": True})
            return

        if path == "/api/watchlist/move":
            wid = int(body.get("id") or 0)
            direction = (body.get("direction") or "up").lower()
            with db_lock:
                conn = get_conn()
                try:
                    rows = conn.execute("SELECT id, sort_order FROM watchlist ORDER BY sort_order ASC, id ASC").fetchall()
                    idx = next((i for i, r in enumerate(rows) if r["id"] == wid), -1)
                    if idx != -1:
                        swap_idx = idx - 1 if direction == "up" else idx + 1
                        if 0 <= swap_idx < len(rows):
                            a_id, a_ord = rows[idx]["id"], rows[idx]["sort_order"]
                            b_id, b_ord = rows[swap_idx]["id"], rows[swap_idx]["sort_order"]
                            if a_ord == b_ord:
                                for pos, r in enumerate(rows):
                                    conn.execute("UPDATE watchlist SET sort_order = ? WHERE id = ?", (pos + 1, r["id"]))
                                a_ord, b_ord = idx + 1, swap_idx + 1
                            conn.execute("UPDATE watchlist SET sort_order = ? WHERE id = ?", (b_ord, a_id))
                            conn.execute("UPDATE watchlist SET sort_order = ? WHERE id = ?", (a_ord, b_id))
                            conn.commit()
                finally:
                    conn.close()
            self._send_json(200, {"ok": True})
            return

        if path == "/api/watchlist/pin":
            wid = int(body.get("id") or 0)
            pinned = 1 if body.get("pinned") else 0
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute("UPDATE watchlist SET pinned = ? WHERE id = ?", (pinned, wid))
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(200, {"ok": True})
            return

        if path == "/api/watchlist/reset":
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute("DELETE FROM watchlist")
                    for idx, (sym, lbl, cat, src_name) in enumerate(DEFAULT_WATCHLIST):
                        conn.execute(
                            "INSERT INTO watchlist (symbol, label, category, source, sort_order, pinned) VALUES (?, ?, ?, ?, ?, ?)",
                            (sym, lbl, cat, src_name, idx + 1, 1 if sym in DEFAULT_PINNED else 0),
                        )
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(200, {"ok": True})
            return

        if path == "/api/news-alerts":
            keyword = (body.get("keyword") or "").strip()
            if len(keyword) < 2:
                self._send_json(400, {"error": "Palavra-chave muito curta."})
                return
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute(
                        "INSERT OR IGNORE INTO news_alerts (keyword, active, created_at) VALUES (?, 1, ?)",
                        (keyword, local_now_str()),
                    )
                    conn.commit()
                finally:
                    conn.close()
            add_log("INFO", f"Alerta de noticia criado: '{keyword}'.")
            self._send_json(201, {"ok": True})
            return

        if path == "/api/news-check-now":
            res = check_news_alerts(force_refresh=True)
            self._send_json(200, {"ok": True, **res})
            return

        if path == "/api/alerts":
            symbol = (body.get("symbol") or "").strip().upper()
            label = (body.get("label") or symbol).strip()
            source = detect_source(symbol, (body.get("source") or "auto").lower())
            condition = body.get("condition", ">=")
            mode = body.get("mode", "once")
            cooldown_min = int(body.get("cooldown_min", 15) or 15)
            notes = (body.get("notes") or "").strip()

            try:
                target_price = float(body.get("target_price"))
            except (TypeError, ValueError):
                self._send_json(400, {"error": "Preco alvo invalido."})
                return

            if not symbol or condition not in (">=", "<="):
                self._send_json(400, {"error": "Simbolo ou condicao invalida."})
                return

            with db_lock:
                conn = get_conn()
                try:
                    cur = conn.execute(
                        """
                        INSERT INTO alerts
                        (symbol, label, source, condition, target_price, mode, cooldown_min, active, notes)
                        VALUES (?, ?, ?, ?, ?, ?, ?, 1, ?)
                        """,
                        (
                            symbol,
                            label,
                            source,
                            condition,
                            target_price,
                            mode if mode in ("once", "repeat") else "once",
                            max(1, cooldown_min),
                            notes,
                        ),
                    )
                    new_id = cur.lastrowid
                    conn.commit()
                finally:
                    conn.close()

            add_log(
                "INFO",
                f"Alerta criado: {symbol} {condition} {format_price(target_price)} ({mode}).",
            )
            check_event.set()
            self._send_json(201, {"ok": True, "id": new_id})
            return

        if path == "/api/check-now":
            result = run_check_cycle()
            cal_res = check_calendar_alerts()
            self._send_json(200, {"ok": True, **result, "cal_sent": cal_res["sent"]})
            return

        self._send_json(404, {"error": "Rota nao encontrada"})

    def do_PATCH(self) -> None:
        m = re.match(r"^/api/alerts/(\d+)$", self.path)
        if not m:
            self._send_json(404, {"error": "Rota nao encontrada"})
            return
        alert_id = int(m.group(1))
        try:
            body = self._read_json()
        except Exception:
            self._send_json(400, {"error": "JSON invalido"})
            return

        active = 1 if body.get("active", True) else 0
        with db_lock:
            conn = get_conn()
            try:
                conn.execute(
                    "UPDATE alerts SET active = ?, last_notified_ts = 0 WHERE id = ?",
                    (active, alert_id),
                )
                conn.commit()
            finally:
                conn.close()
        if active:
            check_event.set()
        self._send_json(200, {"ok": True})

    def do_DELETE(self) -> None:
        if self.path.startswith("/api/") and not self._is_authorized():
            self._send_json(401, {"error": "PIN de acesso necessario", "auth_required": True})
            return
        m_alert = re.match(r"^/api/alerts/(\d+)$", self.path)
        if m_alert:
            alert_id = int(m_alert.group(1))
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute("DELETE FROM alerts WHERE id = ?", (alert_id,))
                    conn.commit()
                finally:
                    conn.close()
            add_log("INFO", f"Alerta #{alert_id} removido.")
            self._send_json(200, {"ok": True})
            return

        m_watch = re.match(r"^/api/watchlist/(\d+)$", self.path)
        if m_watch:
            wid = int(m_watch.group(1))
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute("DELETE FROM watchlist WHERE id = ?", (wid,))
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(200, {"ok": True})
            return

        m_news = re.match(r"^/api/news-alerts/(\d+)$", self.path)
        if m_news:
            nid = int(m_news.group(1))
            with db_lock:
                conn = get_conn()
                try:
                    conn.execute("DELETE FROM news_alerts WHERE id = ?", (nid,))
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(200, {"ok": True})
            return

        self._send_json(404, {"error": "Rota nao encontrada"})


def main() -> None:
    init_db()
    threading.Thread(target=monitor_loop, daemon=True).start()
    threading.Thread(target=watchlist_warmer_loop, daemon=True).start()
    threading.Thread(target=news_and_briefing_loop, daemon=True).start()
    threading.Thread(target=calendar_warmer_loop, daemon=True).start()
    class QuietThreadingHTTPServer(ThreadingHTTPServer):
        def handle_error(self, request, client_address) -> None:
            import sys as _sys
            exc = _sys.exc_info()[1]
            if isinstance(exc, (BrokenPipeError, ConnectionResetError, ConnectionAbortedError)):
                return
            super().handle_error(request, client_address)

    server = QuietThreadingHTTPServer(("0.0.0.0", PORT), AppHandler)
    lan_ip = get_local_ip()
    print("=" * 58)
    print(f"  ALERTA MERCADO ZAP {APP_VERSION} - TERMINAL ONLINE")
    print(f"  No PC:       http://localhost:{PORT}")
    print(f"  No Telefone: http://{lan_ip}:{PORT} (mesmo Wi-Fi)")
    print("=" * 58)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nEncerrando Alerta Mercado Zap...")
        server.server_close()


if __name__ == "__main__":
    main()
