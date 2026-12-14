#!/usr/bin/env python3
"""
Alerta Mercado Pro v8.1
- Cotacoes em tempo real (TradingView Scanner robusto com auto-isolamento + AwesomeAPI + Binance + Yahoo fallback) via SSE
- Motor de Alertas 1s sem WhatsApp: Sirene no Navegador/Celular + Som nativo no Linux (PC) + Push ntfy.sh
- Resumo Diario Institucional completo (Brasil/DI, EUA/Fed, Indices, Forex, Commodities e Cripto)
- Traducao automatica para Portugues (pt-BR) de noticias e calendario economico
"""

import concurrent.futures
import email.utils
import hashlib
import io
import json
import math
import os
import queue
import re
import shutil
import socket
import struct
import subprocess
import sys
import sqlite3
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import wave
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

APP_VERSION = "v9.0"
BASE_DIR = Path(__file__).resolve().parent
DB_PATH = Path(os.environ.get("DB_PATH", str(BASE_DIR / "alerts.db")))
STATIC_DIR = BASE_DIR / "static"
SIREN_WAV_PATH = BASE_DIR / "siren_alert.wav"
PORT = int(os.environ.get("PORT", "8080"))
ACCESS_PIN = os.environ.get("ACCESS_PIN", "").strip()
BRT_TZ = timezone(timedelta(hours=-3))

db_lock = threading.Lock()
cache_lock = threading.Lock()
news_lock = threading.Lock()
cal_lock = threading.Lock()
trans_lock = threading.Lock()
sse_lock = threading.Lock()
check_event = threading.Event()

quote_cache: dict[tuple[str, str], dict] = {}
last_good_cache: dict[tuple[str, str], dict] = {}
news_cache: dict = {"ts": 0.0, "items": []}
cal_cache: dict = {"ts": 0.0, "items": []}
trans_cache: dict[str, str] = {}
sse_clients: list[queue.Queue] = []

QUOTE_TTL_SEC = 4.0
NEWS_TTL_SEC = 150
CAL_TTL_SEC = 600

CFD_PROVIDERS = {
    "oanda": "OANDA",
    "fxcm": "FX",
    "capitalcom": "CAPITALCOM",
    "pepperstone": "PEPPERSTONE",
}

TV_FOREX_BASE = {
    "AUDUSD=X": "AUDUSD",
    "NZDUSD=X": "NZDUSD",
    "GBPUSD=X": "GBPUSD",
    "USDCAD=X": "USDCAD",
    "EURUSD=X": "EURUSD",
    "USDJPY=X": "USDJPY",
    "USDCHF=X": "USDCHF",
    "USDMXN=X": "USDMXN",
}

# Tickers primarios validados no TradingView (1 ticker confiavel por ativo para evitar HTTP 400 em lote)
TV_GLOBAL_PRIMARY: dict[str, str] = {
    "USDBRL=X": "FX_IDC:USDBRL",
    # Indices CFD Spot
    "US500": "SP:SPX",
    "US100": "NASDAQ:NDX",
    "US30": "TVC:DJI",
    "US2000": "TVC:RUT",
    "DE40": "TVC:DEU40",
    "UK100": "TVC:UKX",
    "EU50": "TVC:SX5E",
    "HK50": "TVC:HSI",
    "JP225": "TVC:NI225",
    "CN50": "TVC:CN50",
    # Commodities CFD Spot
    "XAUUSD": "TVC:GOLD",
    "XAGUSD": "TVC:SILVER",
    "USOIL": "TVC:USOIL",
    "UKOIL": "TVC:UKOIL",
    "COPPER": "COMEX:HG1!",
    # Compatibilidade simbolos futuros
    "^GSPC": "CME_MINI:ES1!",
    "NQ=F": "CME_MINI:NQ1!",
    "RTY=F": "CME_MINI:RTY1!",
    "YM=F": "CBOT_MINI:YM1!",
    "^HSI": "TVC:HSI",
    "^N225": "TVC:NI225",
    "^GDAXI": "TVC:DEU40",
    "^FTSE": "TVC:UKX",
    "^STOXX50E": "TVC:SX5E",
    "GC=F": "COMEX:GC1!",
    "BZ=F": "ICEEUR:BRN1!",
    "CL=F": "NYMEX:CL1!",
    # Macro & Juros Globais
    "DX-Y.NYB": "TVC:DXY",
    "^VIX": "TVC:VIX",
    "US10Y": "TVC:US10Y",
    "US02Y": "TVC:US02Y",
    "US30Y": "TVC:US30Y",
    "ZN=F": "CBOT:ZN1!",
    "ZB=F": "CBOT:ZB1!",
    "ZQ=F": "CBOT:ZQ1!",
    "ZT=F": "CBOT:ZT1!",
    # Brasil B3 & Curva DI
    "^BVSP": "BMFBOVESPA:IBOV",
    "WIN=F": "BMFBOVESPA:WIN1!",
    "WDO=F": "BMFBOVESPA:WDO1!",
    "DI11!": "BMFBOVESPA:DI11!",
    "DI1F27": "BMFBOVESPA:DI1F2027",
    "DI1F28": "BMFBOVESPA:DI1F2028",
    "DI1F29": "BMFBOVESPA:DI1F2029",
    "DI1F30": "BMFBOVESPA:DI1F2030",
    "DI1F31": "BMFBOVESPA:DI1F2031",
    "DI1F33": "BMFBOVESPA:DI1F2033",
    "BR10Y": "TVC:BR10Y",
}

YAHOO_FUTURES_FALLBACK = {
    "^GSPC": "ES=F",
    "US500": "^GSPC",
    "US100": "^NDX",
    "US30": "^DJI",
    "US2000": "^RUT",
    "DE40": "^GDAXI",
    "UK100": "^FTSE",
    "EU50": "^STOXX50E",
    "HK50": "^HSI",
    "JP225": "^N225",
    "XAUUSD": "GC=F",
    "XAGUSD": "SI=F",
    "USOIL": "CL=F",
    "UKOIL": "BZ=F",
    "COPPER": "HG=F",
    "US10Y": "^TNX",
    "US30Y": "^TYX",
    "BTCUSD": "BTC-USD",
    "ETHUSD": "ETH-USD",
    "SOLUSD": "SOL-USD",
}

DEFAULT_WATCHLIST = [
    # Brasil (Tempo Real B3 / TradingView / AwesomeAPI)
    ("USDBRL=X", "USD/BRL", "Brasil", "yahoo"),
    ("WIN=F", "Mini Indice (WIN)", "Brasil", "yahoo"),
    ("WDO=F", "Mini Dolar (WDO)", "Brasil", "yahoo"),
    ("^BVSP", "Ibovespa (B3)", "Brasil", "yahoo"),
    ("DI11!", "DI1 Futuro Atual (B3)", "Brasil", "yahoo"),
    ("DI1F27", "DI1 Jan/27 (B3)", "Brasil", "yahoo"),
    ("DI1F28", "DI1 Jan/28 (B3)", "Brasil", "yahoo"),
    ("DI1F29", "DI1 Jan/29 (B3)", "Brasil", "yahoo"),
    ("DI1F30", "DI1 Jan/30 (B3)", "Brasil", "yahoo"),
    ("DI1F31", "DI1 Jan/31 (B3)", "Brasil", "yahoo"),
    ("DI1F33", "DI1 Jan/33 (B3)", "Brasil", "yahoo"),
    ("BR10Y", "Juros Brasil 10A (BR10Y)", "Brasil", "yahoo"),
    # cTrader / Pepperstone (Tempo Real Tick-a-Tick)
    ("US500", "US500 (S&P 500)", "Indices", "ctrader"),
    ("NAS100", "NAS100 (Nasdaq 100)", "Indices", "ctrader"),
    ("US30", "US30 (Dow Jones)", "Indices", "ctrader"),
    ("US2000", "US2000 (Russell 2000)", "Indices", "ctrader"),
    ("GER40", "GER40 (DAX 40)", "Indices", "ctrader"),
    ("UK100", "UK100 (FTSE 100)", "Indices", "ctrader"),
    ("EUSTX50", "EUSTX50 (Euro Stoxx 50)", "Indices", "ctrader"),
    ("HK50", "HK50 (Hang Seng)", "Indices", "ctrader"),
    ("JPN225", "JPN225 (Nikkei 225)", "Indices", "ctrader"),
    ("EURUSD", "EUR/USD", "Forex", "ctrader"),
    ("GBPUSD", "GBP/USD", "Forex", "ctrader"),
    ("USDJPY", "USD/JPY", "Forex", "ctrader"),
    ("AUDUSD", "AUD/USD", "Forex", "ctrader"),
    ("USDCHF", "USD/CHF", "Forex", "ctrader"),
    ("USDCAD", "USD/CAD", "Forex", "ctrader"),
    ("XAUUSD", "Ouro Spot (XAU/USD)", "Commodities", "ctrader"),
    ("XAGUSD", "Prata Spot (XAG/USD)", "Commodities", "ctrader"),
    ("XTIUSD", "Petroleo WTI (XTIUSD)", "Commodities", "ctrader"),
    ("XBRUSD", "Petroleo Brent (XBRUSD)", "Commodities", "ctrader"),
    ("BTCUSD", "Bitcoin (BTC/USD)", "Cripto", "ctrader"),
    ("ETHUSD", "Ethereum (ETH/USD)", "Cripto", "ctrader"),
    ("SOLUSD", "Solana (SOL/USD)", "Cripto", "ctrader"),
]

DEFAULT_PINNED = {"USDBRL=X", "WIN=F", "US500", "EURUSD", "XAUUSD", "BTCUSD"}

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
        "name": "MACRO BR",
        "category": "Brasil",
        "lang": "pt",
        "url": "https://news.google.com/rss/search?q=dolar+OR+selic+OR+copom+OR+ipca+OR+ibovespa+OR+fiscal&hl=pt-BR&gl=BR&ceid=BR:pt-419",
    },
    {
        "name": "CRIPTO",
        "category": "Cripto",
        "lang": "en",
        "url": "https://www.coindesk.com/arc/outboundfeeds/rss/",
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
]


def now_brt() -> datetime:
    return datetime.now(BRT_TZ)


def local_now_str() -> str:
    return now_brt().strftime("%d/%m %H:%M:%S")


def ensure_siren_wav() -> Path:
    if SIREN_WAV_PATH.exists():
        return SIREN_WAV_PATH
    try:
        sample_rate = 22050
        duration = 1.6
        n_samples = int(sample_rate * duration)
        with wave.open(str(SIREN_WAV_PATH), "w") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(sample_rate)
            frames = bytearray()
            for i in range(n_samples):
                t = i / sample_rate
                freq = 820.0 + 180.0 * math.sin(2.0 * math.pi * 2.5 * t)
                val = int(26000 * math.sin(2.0 * math.pi * freq * t))
                frames.extend(struct.pack("<h", val))
            wf.writeframes(bytes(frames))
    except Exception:
        pass
    return SIREN_WAV_PATH


def trigger_pc_native_alert(title: str, body: str, play_sound: bool = True) -> None:
    def _run():
        try:
            if shutil.which("notify-send"):
                subprocess.Popen(
                    ["notify-send", "-u", "critical", "-a", "Alerta Mercado", title, body],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
        except Exception:
            pass
        if play_sound:
            try:
                wav_path = ensure_siren_wav()
                if wav_path.exists():
                    for player in ("paplay", "pw-play", "aplay", "ffplay"):
                        exe = shutil.which(player)
                        if exe:
                            args = [exe, str(wav_path)]
                            if player == "ffplay":
                                args = [exe, "-nodisp", "-autoexit", "-loglevel", "quiet", str(wav_path)]
                            for _ in range(2):
                                p = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                                p.wait(timeout=3)
                            return
                sys.stdout.write("\a")
                sys.stdout.flush()
            except Exception:
                pass

    threading.Thread(target=_run, daemon=True).start()


def send_ntfy_push(topic: str, title: str, message: str, priority: str = "urgent") -> tuple[bool, str]:
    clean_topic = re.sub(r"[^a-zA-Z0-9_-]", "", (topic or "").strip())
    if not clean_topic:
        return False, "Topico ntfy nao configurado."
    url = f"https://ntfy.sh/{clean_topic}"
    req = urllib.request.Request(
        url,
        data=message.encode("utf-8"),
        headers={
            "Title": title[:100].encode("ascii", "ignore").decode("ascii") or "Alerta Mercado",
            "Priority": priority,
            "Tags": "rotating_light,chart_with_upwards_trend",
            "User-Agent": f"AlertaMercado/{APP_VERSION}",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=8) as resp:
            if 200 <= resp.status < 300:
                return True, "Push ntfy enviado."
            return False, f"ntfy HTTP {resp.status}"
    except Exception as exc:
        return False, f"Erro ntfy: {exc}"


def broadcast_sse(event_name: str, payload: dict) -> None:
    msg = f"event: {event_name}\ndata: {json.dumps(payload, ensure_ascii=False)}\n\n"
    with sse_lock:
        dead = []
        for q in sse_clients:
            try:
                if q.qsize() > 25:
                    try:
                        q.get_nowait()
                    except queue.Empty:
                        pass
                q.put_nowait(msg)
            except Exception:
                dead.append(q)
        for d in dead:
            if d in sse_clients:
                sse_clients.remove(d)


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
                ("cfd_provider", "oanda"),
                ("ntfy_topic", ""),
                ("pc_siren_enabled", "1"),
                ("interval_sec", "1"),
                ("briefing_open", "1"),
                ("briefing_mid", "1"),
                ("briefing_close", "1"),
                ("cal_alert_high", "1"),
                ("cal_currencies", "USD,EUR,GBP,JPY,BRL"),
            ]
            for k, v in defaults:
                conn.execute("INSERT OR IGNORE INTO config (key, value) VALUES (?, ?)", (k, v))
            cols_wl = {r["name"] for r in conn.execute("PRAGMA table_info(watchlist)").fetchall()}
            if "sort_order" not in cols_wl:
                conn.execute("ALTER TABLE watchlist ADD COLUMN sort_order INTEGER NOT NULL DEFAULT 0")
            if "pinned" not in cols_wl:
                conn.execute("ALTER TABLE watchlist ADD COLUMN pinned INTEGER NOT NULL DEFAULT 0")

            # Sincroniza watchlist padrao para garantir todos os ativos CFD e B3 atualizados
            conn.execute("DELETE FROM watchlist")
            for idx, (sym, lbl, cat, src_name) in enumerate(DEFAULT_WATCHLIST):
                conn.execute(
                    "INSERT INTO watchlist (symbol, label, category, source, sort_order, pinned) VALUES (?, ?, ?, ?, ?, ?)",
                    (sym, lbl, cat, src_name, idx + 1, 1 if sym in DEFAULT_PINNED else 0),
                )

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
            prov = (cfg.get("cfd_provider", "oanda") or "oanda").lower()
            if prov not in CFD_PROVIDERS:
                prov = "oanda"
            return {
                "cfd_provider": prov,
                "ntfy_topic": cfg.get("ntfy_topic", ""),
                "pc_siren_enabled": cfg.get("pc_siren_enabled", "1") == "1",
                "interval_sec": max(1, min(60, int(cfg.get("interval_sec", "1") or "1"))),
                "briefing_open": cfg.get("briefing_open", "1") == "1",
                "briefing_mid": cfg.get("briefing_mid", "1") == "1",
                "briefing_close": cfg.get("briefing_close", "1") == "1",
                "cal_alert_high": cfg.get("cal_alert_high", "1") == "1",
                "cal_currencies": cfg.get("cal_currencies", "USD,EUR,GBP,JPY,BRL"),
                "ctrader_client_id": cfg.get("ctrader_client_id", "") or os.environ.get("CTRADER_CLIENT_ID", ""),
                "ctrader_client_secret": cfg.get("ctrader_client_secret", "") or os.environ.get("CTRADER_CLIENT_SECRET", ""),
                "ctrader_access_token": cfg.get("ctrader_access_token", "") or os.environ.get("CTRADER_ACCESS_TOKEN", ""),
                "ctrader_account_id": cfg.get("ctrader_account_id", "") or os.environ.get("CTRADER_ACCOUNT_ID", ""),
                "ctrader_env": (cfg.get("ctrader_env", "") or os.environ.get("CTRADER_ENV", "live") or "live").lower(),
            }
        finally:
            conn.close()


def save_config(body: dict) -> dict:
    current = get_config()
    prov = (body.get("cfd_provider", current["cfd_provider"]) or "oanda").lower()
    if prov not in CFD_PROVIDERS:
        prov = "oanda"
    clean_ntfy = re.sub(r"[^a-zA-Z0-9_-]", "", (body.get("ntfy_topic", current["ntfy_topic"]) or "").strip())
    safe_interval = max(1, min(60, int(body.get("interval_sec", current["interval_sec"]) or 1)))

    updates = {
        "cfd_provider": prov,
        "ntfy_topic": clean_ntfy,
        "pc_siren_enabled": "1" if body.get("pc_siren_enabled", current["pc_siren_enabled"]) else "0",
        "interval_sec": str(safe_interval),
        "briefing_open": "1" if body.get("briefing_open", current["briefing_open"]) else "0",
        "briefing_mid": "1" if body.get("briefing_mid", current["briefing_mid"]) else "0",
        "briefing_close": "1" if body.get("briefing_close", current["briefing_close"]) else "0",
        "cal_alert_high": "1" if body.get("cal_alert_high", current["cal_alert_high"]) else "0",
        "cal_currencies": (body.get("cal_currencies", current["cal_currencies"]) or "USD,EUR,BRL").upper(),
        "ctrader_client_id": (body.get("ctrader_client_id", current["ctrader_client_id"]) or "").strip(),
        "ctrader_client_secret": current["ctrader_client_secret"] if body.get("ctrader_client_secret") in (None, "", "******") else str(body.get("ctrader_client_secret")).strip(),
        "ctrader_access_token": current["ctrader_access_token"] if body.get("ctrader_access_token") in (None, "", "******") else str(body.get("ctrader_access_token")).strip(),
        "ctrader_account_id": re.sub(r"[^0-9]", "", str(body.get("ctrader_account_id", current["ctrader_account_id"]) or "")),
        "ctrader_env": "demo" if str(body.get("ctrader_env", current["ctrader_env"])).lower() == "demo" else "live",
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
    restart_ctrader_feed_async()
    return get_config()


def detect_source(symbol: str, requested_source: str = "auto") -> str:
    if requested_source in ("binance", "yahoo", "ctrader"):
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


def fetch_awesomeapi_usdbrl() -> dict | None:
    try:
        req = urllib.request.Request(
            "https://economia.awesomeapi.com.br/json/last/USD-BRL",
            headers={"User-Agent": f"AlertaMercado/{APP_VERSION}"},
        )
        with urllib.request.urlopen(req, timeout=4) as resp:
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


TV_BAD_TICKERS: dict[str, float] = {}
TV_BAD_TTL_SEC = 300.0
_YAHOO_CRUMB_CACHE: dict[str, object] = {"ts": 0.0, "crumb": None, "opener": None}
_YAHOO_CRUMB_LOCK = threading.Lock()


def _tv_post_scan(market: str, tickers: list[str]) -> list[dict]:
    url = f"https://scanner.tradingview.com/{market}/scan"
    payload = json.dumps(
        {
            "symbols": {"tickers": tickers},
            "columns": ["close", "change", "high", "low", "update_mode"],
        }
    ).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={
            "Content-Type": "application/json",
            "Origin": "https://www.tradingview.com",
            "Referer": "https://www.tradingview.com/",
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=6) as resp:
        data = json.loads(resp.read().decode("utf-8"))
        return data.get("data", [])


def fetch_tradingview_scan(market: str, tv_to_sym: dict[str, str]) -> dict[str, dict]:
    if not tv_to_sym:
        return {}
    now = time.time()
    tickers = [t for t in tv_to_sym.keys() if (now - TV_BAD_TICKERS.get(t, 0.0)) >= TV_BAD_TTL_SEC]
    if not tickers:
        return {}
    rows: list[dict] = []
    try:
        rows = _tv_post_scan(market, tickers)
    except Exception:
        # Se algum ticker invalido quebrar o lote, divide para salvar os validos
        if len(tickers) > 1:
            mid = len(tickers) // 2
            res = {}
            res.update(fetch_tradingview_scan(market, {k: tv_to_sym[k] for k in tickers[:mid]}))
            res.update(fetch_tradingview_scan(market, {k: tv_to_sym[k] for k in tickers[mid:]}))
            return res
        TV_BAD_TICKERS[tickers[0]] = time.time()
        return {}

    out: dict[str, dict] = {}
    for row in rows:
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
        is_closed = upd_mode in ("end_of_day", "delayed_streaming") or (
            (orig_sym in ("^BVSP", "WIN=F", "WDO=F") or orig_sym.startswith("DI1"))
            and not (9 <= now_brt().hour < 18)
        )
        src_tag = tv_sym.split(":")[0].lower() if ":" in tv_sym else "tradingview"
        q = {
            "symbol": orig_sym,
            "source": src_tag,
            "price": price,
            "change_pct": chg,
            "high": hi,
            "low": lo,
            "market_closed": is_closed,
        }
        _store_quote(orig_sym, "yahoo", q)
        out[orig_sym] = q
    return out


def fetch_binance_batch(symbols: list[str]) -> dict[str, dict]:
    """Busca Binance Spot para pares USDT e tambem mapeia BTCUSD/ETHUSD/SOLUSD caso necessario."""
    if not symbols:
        return {}
    clean = [s.strip().upper() for s in symbols]
    binance_req = []
    map_back: dict[str, list[str]] = {}
    for s in clean:
        bsym = s + "T" if s in ("BTCUSD", "ETHUSD", "SOLUSD") else s
        if bsym not in map_back:
            map_back[bsym] = []
            binance_req.append(bsym)
        map_back[bsym].append(s)

    out: dict[str, dict] = {}
    try:
        encoded = urllib.parse.quote(json.dumps(binance_req, separators=(",", ":")))
        url = f"https://api.binance.com/api/v3/ticker/24hr?symbols={encoded}"
        req = urllib.request.Request(url, headers={"User-Agent": f"AlertaMercado/{APP_VERSION}"})
        with urllib.request.urlopen(req, timeout=4) as resp:
            rows = json.loads(resp.read().decode("utf-8"))
            for row in rows:
                bsym = row["symbol"]
                for orig_sym in map_back.get(bsym, []):
                    src_cache = "binance" if detect_source(orig_sym) == "binance" else "yahoo"
                    q = {
                        "symbol": orig_sym,
                        "source": "binance",
                        "price": float(row["lastPrice"]),
                        "change_pct": round(float(row.get("priceChangePercent", 0.0)), 2),
                        "high": float(row.get("highPrice", 0.0)),
                        "low": float(row.get("lowPrice", 0.0)),
                        "market_closed": False,
                    }
                    _store_quote(orig_sym, src_cache, q)
                    out[orig_sym] = q
    except Exception:
        pass
    missing_crypto = [s for s in clean if s not in out]
    if missing_crypto:
        out.update(fetch_kraken_batch(missing_crypto))
    missing_crypto2 = [s for s in clean if s not in out]
    if missing_crypto2:
        out.update(fetch_coingecko_batch(missing_crypto2))
    return out


def fetch_kraken_batch(symbols: list[str]) -> dict[str, dict]:
    """Fallback global de cripto (funciona inclusive em IPs dos EUA/Render)."""
    if not symbols:
        return {}
    pair_map = {
        "BTCUSD": "XBTUSD", "BTCUSDT": "XBTUSD",
        "ETHUSD": "ETHUSD", "ETHUSDT": "ETHUSD",
        "SOLUSD": "SOLUSD", "SOLUSDT": "SOLUSD",
    }
    wanted = [s.strip().upper() for s in symbols if s.strip().upper() in pair_map]
    if not wanted:
        return {}
    out: dict[str, dict] = {}
    try:
        pairs = ",".join(sorted({pair_map[s] for s in wanted}))
        url = f"https://api.kraken.com/0/public/Ticker?pair={pairs}"
        req = urllib.request.Request(url, headers={"User-Agent": f"AlertaMercado/{APP_VERSION}"})
        with urllib.request.urlopen(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8")).get("result", {})
        kraken_aliases = {
            "XXBTZUSD": "XBTUSD", "XBTUSD": "XBTUSD",
            "XETHZUSD": "ETHUSD", "ETHUSD": "ETHUSD",
            "SOLUSD": "SOLUSD",
        }
        by_pair: dict[str, dict] = {}
        for k_pair, info in data.items():
            norm = kraken_aliases.get(k_pair, k_pair)
            last_p = float(info["c"][0])
            open_p = float(info["o"]) if info.get("o") else None
            chg = round((last_p - open_p) / open_p * 100.0, 2) if open_p else None
            by_pair[norm] = {
                "price": last_p,
                "change_pct": chg,
                "high": float(info["h"][1]) if info.get("h") else None,
                "low": float(info["l"][1]) if info.get("l") else None,
            }
        for orig_sym in wanted:
            info = by_pair.get(pair_map[orig_sym])
            if not info:
                continue
            src_cache = "binance" if detect_source(orig_sym) == "binance" else "yahoo"
            q = {
                "symbol": orig_sym,
                "source": "kraken",
                **info,
                "market_closed": False,
            }
            _store_quote(orig_sym, src_cache, q)
            out[orig_sym] = q
    except Exception:
        pass
    return out


def fetch_tradingview_crypto_usd(symbols: list[str]) -> dict[str, dict]:
    if not symbols:
        return {}
    tv_to_sym: dict[str, str] = {}
    for sym in symbols:
        s = sym.strip().upper()
        if s in ("BTCUSD", "ETHUSD", "SOLUSD"):
            tv_to_sym[f"COINBASE:{s}"] = s
    if not tv_to_sym:
        return {}
    try:
        rows = _tv_post_scan("crypto", list(tv_to_sym.keys()))
    except Exception:
        return {}
    out: dict[str, dict] = {}
    for row in rows:
        tv_sym = row.get("s")
        vals = row.get("d", [])
        orig_sym = tv_to_sym.get(tv_sym)
        if not orig_sym or not vals or vals[0] is None:
            continue
        q = {
            "symbol": orig_sym,
            "source": "coinbase",
            "price": float(vals[0]),
            "change_pct": round(float(vals[1]), 2) if vals[1] is not None else None,
            "high": float(vals[2]) if len(vals) > 2 and vals[2] is not None else None,
            "low": float(vals[3]) if len(vals) > 3 and vals[3] is not None else None,
            "market_closed": False,
        }
        _store_quote(orig_sym, "yahoo", q)
        out[orig_sym] = q
    return out


def _get_yahoo_opener_and_crumb():
    import http.cookiejar
    with _YAHOO_CRUMB_LOCK:
        now = time.time()
        if _YAHOO_CRUMB_CACHE["opener"] and _YAHOO_CRUMB_CACHE["crumb"] and (now - float(_YAHOO_CRUMB_CACHE["ts"])) < 2700:
            return _YAHOO_CRUMB_CACHE["opener"], _YAHOO_CRUMB_CACHE["crumb"]
        cj = http.cookiejar.CookieJar()
        opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))
        opener.addheaders = [
            ("User-Agent", "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36"),
            ("Accept", "application/json,text/html,*/*"),
        ]
        try:
            opener.open("https://fc.yahoo.com", timeout=5).read()
        except Exception:
            pass
        crumb = opener.open("https://query1.finance.yahoo.com/v1/test/getcrumb", timeout=5).read().decode("utf-8").strip()
        if crumb and "<" not in crumb:
            _YAHOO_CRUMB_CACHE["opener"] = opener
            _YAHOO_CRUMB_CACHE["crumb"] = crumb
            _YAHOO_CRUMB_CACHE["ts"] = now
            return opener, crumb
    return None, None


def fetch_yahoo_batch_v7(symbols: list[str]) -> dict[str, dict]:
    """Busca todos os simbolos faltantes em 1 unica chamada no Yahoo Finance v7."""
    if not symbols:
        return {}
    out: dict[str, dict] = {}
    y_to_orig: dict[str, list[str]] = {}
    for sym in symbols:
        s = sym.strip().upper()
        ys = YAHOO_FUTURES_FALLBACK.get(s, s)
        y_to_orig.setdefault(ys, []).append(s)
    try:
        opener, crumb = _get_yahoo_opener_and_crumb()
        if not opener or not crumb:
            return {}
        y_list = ",".join(urllib.parse.quote(k) for k in y_to_orig.keys())
        url = f"https://query1.finance.yahoo.com/v7/finance/quote?symbols={y_list}&crumb={urllib.parse.quote(crumb)}"
        raw = opener.open(url, timeout=6).read().decode("utf-8")
        rows = json.loads(raw).get("quoteResponse", {}).get("result", [])
        for row in rows:
            ys = row.get("symbol")
            price = row.get("regularMarketPrice")
            if price is None:
                continue
            price = float(price)
            chg = row.get("regularMarketChangePercent")
            hi = row.get("regularMarketDayHigh")
            lo = row.get("regularMarketDayLow")
            closed = str(row.get("marketState", "")).upper() not in ("REGULAR", "PRE", "POST", "")
            for orig_sym in y_to_orig.get(ys, []):
                q = {
                    "symbol": orig_sym,
                    "source": "yahoo",
                    "price": price,
                    "change_pct": round(float(chg), 2) if chg is not None else None,
                    "high": float(hi) if hi is not None else None,
                    "low": float(lo) if lo is not None else None,
                    "market_closed": closed,
                }
                src_cache = "binance" if detect_source(orig_sym) == "binance" else "yahoo"
                _store_quote(orig_sym, src_cache, q)
                out[orig_sym] = q
    except Exception:
        with _YAHOO_CRUMB_LOCK:
            _YAHOO_CRUMB_CACHE["ts"] = 0.0
    return out


def fetch_erapi_forex(symbols: list[str]) -> dict[str, dict]:
    """Fallback de 1 chamada para todos os pares Forex (funciona em qualquer IP)."""
    if not symbols:
        return {}
    out: dict[str, dict] = {}
    try:
        req = urllib.request.Request(
            "https://open.er-api.com/v6/latest/USD",
            headers={"User-Agent": f"AlertaMercado/{APP_VERSION}"},
        )
        with urllib.request.urlopen(req, timeout=5) as resp:
            rates = json.loads(resp.read().decode("utf-8")).get("rates", {})
        if not rates:
            return {}
        for s in symbols:
            su = s.strip().upper()
            p_val = None
            if su == "USDBRL=X" and rates.get("BRL"):
                p_val = float(rates["BRL"])
            elif su == "EURUSD=X" and rates.get("EUR"):
                p_val = 1.0 / float(rates["EUR"])
            elif su == "GBPUSD=X" and rates.get("GBP"):
                p_val = 1.0 / float(rates["GBP"])
            elif su == "AUDUSD=X" and rates.get("AUD"):
                p_val = 1.0 / float(rates["AUD"])
            elif su == "USDJPY=X" and rates.get("JPY"):
                p_val = float(rates["JPY"])
            elif su == "USDCHF=X" and rates.get("CHF"):
                p_val = float(rates["CHF"])
            elif su == "USDCAD=X" and rates.get("CAD"):
                p_val = float(rates["CAD"])
            elif su == "USDMXN=X" and rates.get("MXN"):
                p_val = float(rates["MXN"])
            if p_val is not None:
                q = {
                    "symbol": su,
                    "source": "er-api",
                    "price": round(p_val, 5),
                    "change_pct": None,
                    "high": None,
                    "low": None,
                    "market_closed": False,
                }
                _store_quote(su, "yahoo", q)
                out[su] = q
    except Exception:
        pass
    return out


def fetch_coingecko_batch(symbols: list[str]) -> dict[str, dict]:
    """Fallback global CoinGecko para cripto."""
    cg_map = {
        "BTCUSD": "bitcoin", "BTCUSDT": "bitcoin",
        "ETHUSD": "ethereum", "ETHUSDT": "ethereum",
        "SOLUSD": "solana", "SOLUSDT": "solana",
    }
    wanted = [s.strip().upper() for s in symbols if s.strip().upper() in cg_map]
    if not wanted:
        return {}
    out: dict[str, dict] = {}
    try:
        ids = ",".join(sorted({cg_map[s] for s in wanted}))
        url = f"https://api.coingecko.com/api/v3/simple/price?ids={ids}&vs_currencies=usd&include_24hr_change=true"
        req = urllib.request.Request(url, headers={"User-Agent": f"AlertaMercado/{APP_VERSION}"})
        with urllib.request.urlopen(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        for orig_sym in wanted:
            row = data.get(cg_map[orig_sym])
            if not row or row.get("usd") is None:
                continue
            src_cache = "binance" if detect_source(orig_sym) == "binance" else "yahoo"
            q = {
                "symbol": orig_sym,
                "source": "coingecko",
                "price": float(row["usd"]),
                "change_pct": round(float(row.get("usd_24h_change", 0.0)), 2) if row.get("usd_24h_change") is not None else None,
                "high": None,
                "low": None,
                "market_closed": False,
            }
            _store_quote(orig_sym, src_cache, q)
            out[orig_sym] = q
    except Exception:
        pass
    return out


def _fetch_yahoo_single(sym: str) -> dict:
    yahoo_sym = YAHOO_FUTURES_FALLBACK.get(sym, sym)
    hosts = ["query1.finance.yahoo.com", "query2.finance.yahoo.com"]
    last_err = None
    for attempt in range(2):
        host = hosts[attempt % len(hosts)]
        url = f"https://{host}/v8/finance/chart/{urllib.parse.quote(yahoo_sym)}?interval=1m&range=1d"
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
                "Accept": "application/json",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=6) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                result = data["chart"]["result"][0]
                meta = result.get("meta", {})
                price = meta.get("regularMarketPrice")
                if price is None:
                    closes = result.get("indicators", {}).get("quote", [{}])[0].get("close", [])
                    for c in reversed(closes):
                        if c is not None:
                            price = c
                            break
                if price is None:
                    raise ValueError(f"Preco indisponivel para {yahoo_sym}")
                price = float(price)
                prev = meta.get("chartPreviousClose") or meta.get("previousClose")
                change_pct = round((price - float(prev)) / float(prev) * 100.0, 2) if prev else None
                return {
                    "symbol": sym,
                    "source": "yahoo",
                    "price": price,
                    "change_pct": change_pct,
                    "high": float(meta["regularMarketDayHigh"]) if meta.get("regularMarketDayHigh") else None,
                    "low": float(meta["regularMarketDayLow"]) if meta.get("regularMarketDayLow") else None,
                    "market_closed": False,
                }
        except Exception as exc:
            last_err = exc
            time.sleep(0.15)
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

    if sym in ("BTCUSD", "ETHUSD", "SOLUSD"):
        res = fetch_tradingview_crypto_usd([sym])
        if sym in res:
            return res[sym]
        res2 = fetch_binance_batch([sym])
        if sym in res2:
            return res2[sym]

    cfg = get_config()
    prov = CFD_PROVIDERS.get(cfg["cfd_provider"], "OANDA")
    if sym in TV_FOREX_BASE:
        pair = TV_FOREX_BASE[sym]
        for pref in (prov, "FX", "OANDA"):
            res = fetch_tradingview_scan("forex", {f"{pref}:{pair}": sym})
            if sym in res:
                return res[sym]

    if sym in TV_GLOBAL_PRIMARY or ":" in sym:
        tv_tick = TV_GLOBAL_PRIMARY.get(sym, sym)
        res = fetch_tradingview_scan("global", {tv_tick: sym})
        if sym in res:
            return res[sym]

    if sym == "USDBRL=X":
        q_aw = fetch_awesomeapi_usdbrl()
        if q_aw:
            return q_aw

    quote = _fetch_yahoo_single(sym)
    _store_quote(sym, src, quote)
    return quote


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

    cfg = get_config()
    prov = CFD_PROVIDERS.get(cfg["cfd_provider"], "FX")

    non_ct_items = [i for i in items if detect_source(i["symbol"], i["source"]) != "ctrader"]
    binance_syms = [
        i["symbol"].upper()
        for i in non_ct_items
        if detect_source(i["symbol"], i["source"]) == "binance"
    ]
    crypto_usd_syms = [
        i["symbol"].upper()
        for i in non_ct_items
        if i["symbol"].upper() in ("BTCUSD", "ETHUSD", "SOLUSD")
    ]
    tv_forex_needed = {
        f"{prov}:{TV_FOREX_BASE[i['symbol'].upper()]}": i["symbol"].upper()
        for i in non_ct_items
        if i["symbol"].upper() in TV_FOREX_BASE
    }
    tv_global_needed = {
        (TV_GLOBAL_PRIMARY[i["symbol"].upper()] if i["symbol"].upper() in TV_FOREX_BASE or i["symbol"].upper() in TV_GLOBAL_PRIMARY else i["symbol"].upper()): i["symbol"].upper()
        for i in non_ct_items
        if i["symbol"].upper() in TV_GLOBAL_PRIMARY or ":" in i["symbol"]
    }

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futs = []
        if binance_syms:
            futs.append(pool.submit(fetch_binance_batch, binance_syms))
        if crypto_usd_syms:
            futs.append(pool.submit(fetch_tradingview_crypto_usd, crypto_usd_syms))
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
    missing_items = []
    with cache_lock:
        for i in non_ct_items:
            sym = i["symbol"].upper()
            src = detect_source(sym, i["source"])
            entry = quote_cache.get((sym, src))
            if not entry or (now - entry["ts"]) >= QUOTE_TTL_SEC:
                missing_items.append(i)

    if missing_items:
        # Fallback rapido: Forex -> FX:, CryptoUSD -> Binance, USDBRL -> AwesomeAPI, WIN=F -> IND1!, outros -> Yahoo
        fx_fallback = {}
        crypto_fallback = []
        yahoo_fallback = []
        for it in missing_items:
            s_up = it["symbol"].upper()
            if s_up in TV_FOREX_BASE:
                fx_fallback[f"FX:{TV_FOREX_BASE[s_up]}"] = s_up
            elif s_up in ("BTCUSD", "ETHUSD", "SOLUSD"):
                crypto_fallback.append(s_up)
            elif s_up == "USDBRL=X":
                if not fetch_awesomeapi_usdbrl():
                    yahoo_fallback.append(it)
            elif s_up == "WIN=F":
                res = fetch_tradingview_scan("global", {"BMFBOVESPA:IND1!": "WIN=F"})
                if "WIN=F" not in res:
                    yahoo_fallback.append(it)
            elif detect_source(s_up, it["source"]) != "binance":
                yahoo_fallback.append(it)

        if fx_fallback:
            got_fx = fetch_tradingview_scan("forex", fx_fallback)
            still_fx = [s for s in fx_fallback.values() if s not in got_fx]
            if still_fx:
                got_er = fetch_erapi_forex(still_fx)
                for s in still_fx:
                    if s not in got_er:
                        yahoo_fallback.append({"symbol": s, "source": "yahoo"})
        if crypto_fallback:
            fetch_binance_batch(crypto_fallback)
        if any(it["symbol"].upper() == "USDBRL=X" for it in yahoo_fallback):
            got_brl = fetch_erapi_forex(["USDBRL=X"])
            if "USDBRL=X" in got_brl:
                yahoo_fallback = [it for it in yahoo_fallback if it["symbol"].upper() != "USDBRL=X"]
        if yahoo_fallback:
            y_syms = [it["symbol"].upper() for it in yahoo_fallback]
            got_v7 = fetch_yahoo_batch_v7(y_syms)
            rem = [it for it in yahoo_fallback if it["symbol"].upper() not in got_v7]
            if rem:
                with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                    def _load_y(item: dict) -> None:
                        try:
                            q = _fetch_yahoo_single(item["symbol"].upper())
                            _store_quote(item["symbol"].upper(), "yahoo", q)
                        except Exception:
                            pass
                    list(pool.map(_load_y, rem[:8]))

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
                    **quote_cache[(item["symbol"].upper(), detect_source(item["symbol"], item["source"]))]["data"],
                    "ok": True,
                }
                for item in items
            ]

    return refresh_watchlist_cache()


def _parse_rss_feed(feed: dict) -> list[dict]:
    items = []
    req = urllib.request.Request(
        feed["url"],
        headers={"User-Agent": f"Mozilla/5.0 (X11; Linux x86_64) AlertaMercado/{APP_VERSION}"},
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
    with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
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

    deduped = deduped[:90]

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


def format_price(val: float) -> str:
    if val >= 1000:
        return f"{val:,.2f}"
    if val >= 10:
        return f"{val:.3f}"
    return f"{val:.5f}"


def _qfmt(quotes: dict, sym: str, prefix: str = "", suffix: str = "") -> str | None:
    q = quotes.get(sym)
    if not q or q.get("price") is None:
        return None
    p = format_price(q["price"])
    chg = q.get("change_pct")
    chg_s = f" ({chg:+.2f}%)" if chg is not None else ""
    return f"{prefix}{p}{suffix}{chg_s}"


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
        "abertura": "Resumo de Abertura dos Mercados",
        "meio": "Resumo de Meio de Pregao",
        "fechamento": "Resumo de Fechamento dos Mercados",
    }
    heading = titles.get(kind, "Resumo Diario Institucional")

    quotes = {q["symbol"]: q for q in fetch_watchlist_quotes() if q.get("ok")}
    news = fetch_all_news(force=False)
    cal = fetch_economic_calendar(force=False)

    br_news = [n["title"].split(" - ")[0] for n in news if n.get("category") == "Brasil"][:3]
    gl_news = [n["title"].split(" - ")[0] for n in news if n.get("category") == "Mercado"][:3]
    geo_news = [n["title"].split(" - ")[0] for n in news if n.get("category") == "Geopolitica"][:2]
    cr_news = [n["title"].split(" - ")[0] for n in news if n.get("category") == "Cripto"][:2]
    high_ev = [f"{e['time_hm']} ({e['country']}) {e['title']}" for e in cal if e.get("is_today") and e.get("impact") == "High"][:4]

    ibov = _qfmt(quotes, "^BVSP") or _qfmt(quotes, "WIN=F") or "-"
    usdbrl = _qfmt(quotes, "USDBRL=X", "R$ ") or "-"
    di27 = _qfmt(quotes, "DI1F27", suffix="%") or "-"
    di30 = _qfmt(quotes, "DI1F30", suffix="%") or "-"
    di33 = _qfmt(quotes, "DI1F33", suffix="%") or "-"
    dxy = _qfmt(quotes, "DX-Y.NYB") or "-"
    vix = _qfmt(quotes, "^VIX") or "-"
    us10y = _qfmt(quotes, "US10Y", suffix="%") or "-"
    us02y = _qfmt(quotes, "US02Y", suffix="%") or "-"
    us500 = _qfmt(quotes, "US500") or _qfmt(quotes, "^GSPC") or "-"
    us100 = _qfmt(quotes, "US100") or _qfmt(quotes, "NQ=F") or "-"
    us30 = _qfmt(quotes, "US30") or _qfmt(quotes, "YM=F") or "-"
    us2000 = _qfmt(quotes, "US2000") or _qfmt(quotes, "RTY=F") or "-"
    de40 = _qfmt(quotes, "DE40") or _qfmt(quotes, "^GDAXI") or "-"
    uk100 = _qfmt(quotes, "UK100") or _qfmt(quotes, "^FTSE") or "-"
    jp225 = _qfmt(quotes, "JP225") or _qfmt(quotes, "^N225") or "-"
    hk50 = _qfmt(quotes, "HK50") or _qfmt(quotes, "^HSI") or "-"
    eurusd = _qfmt(quotes, "EURUSD=X") or "-"
    gbpusd = _qfmt(quotes, "GBPUSD=X") or "-"
    usdjpy = _qfmt(quotes, "USDJPY=X") or "-"
    audusd = _qfmt(quotes, "AUDUSD=X") or "-"
    usdchf = _qfmt(quotes, "USDCHF=X") or "-"
    xau = _qfmt(quotes, "XAUUSD", "US$ ") or _qfmt(quotes, "GC=F", "US$ ") or "-"
    xag = _qfmt(quotes, "XAGUSD", "US$ ") or "-"
    ukoil = _qfmt(quotes, "UKOIL", "US$ ") or _qfmt(quotes, "BZ=F", "US$ ") or "-"
    usoil = _qfmt(quotes, "USOIL", "US$ ") or _qfmt(quotes, "CL=F", "US$ ") or "-"
    btc = _qfmt(quotes, "BTCUSD", "US$ ") or _qfmt(quotes, "BTCUSDT", "US$ ") or "-"
    eth = _qfmt(quotes, "ETHUSD", "US$ ") or "-"
    sol = _qfmt(quotes, "SOLUSD", "US$ ") or "-"

    lead = (
        f"O Ibovespa marca {ibov}, enquanto o dólar comercial negocia a {usdbrl} e a curva de juros futuros "
        f"reflete DI Jan/27 a {di27} e DI Jan/33 a {di33}. No exterior, o US500 (S&P 500) opera em {us500} "
        f"e o US100 (Nasdaq 100) em {us100}, com Europa e Ásia acompanhando o apetite global a risco "
        f"(Nikkei 225 em {jp225} e DAX em {de40}). O pano de fundo segue ditado pelo dólar global (DXY a {dxy}), "
        f"Treasury de 10 anos a {us10y}, VIX em {vix} e Bitcoin negociado a {btc}."
    )

    sections = [
        {
            "title": "Brasil, Risco Fiscal e Curva de Juros (DI)",
            "body": (
                f"Na B3, o Ibovespa acompanha {ibov}, com o câmbio local em {usdbrl}. "
                f"Nos vértices de juros futuros, o DI Jan/27 está em {di27}, Jan/30 em {di30} e Jan/33 em {di33}. "
                + (f"Principais vetores locais no radar: {'; '.join(br_news)}." if br_news else "Sem novos destaques locais no feed neste momento.")
            ),
        },
        {
            "title": "EUA, Fed, Juros Globais e Índices",
            "body": (
                f"Em Wall Street, os índices marcam US500 em {us500}, US100 em {us100}, US30 em {us30} e US2000 em {us2000}. "
                f"Na curva americana, o Treasury de 2 anos está em {us02y} e o de 10 anos em {us10y}, com o termômetro de volatilidade VIX em {vix}. "
                f"Na Europa e Ásia: DE40 a {de40}, UK100 a {uk100}, HK50 a {hk50} e JP225 a {jp225}. "
                + (f"Manchetes globais: {'; '.join(gl_news)}. " if gl_news else "")
                + (f"Agenda de alto impacto hoje (BRT): {', '.join(high_ev)}." if high_ev else "")
            ),
        },
        {
            "title": "Forex e Fluxo Cambial",
            "body": (
                f"O índice DXY opera em {dxy}, ditando o ritmo das principais divisas: EUR/USD em {eurusd}, GBP/USD em {gbpusd}, "
                f"USD/JPY em {usdjpy}, AUD/USD em {audusd} e USD/CHF em {usdchf}. "
                + (f"No radar geopolítico com impacto cambial: {'; '.join(geo_news)}." if geo_news else "Fluxo segue guiado pelo diferencial de juros entre Fed e demais bancos centrais.")
            ),
        },
        {
            "title": "Commodities: Petróleo, Ouro e Metais",
            "body": (
                f"Na energia, o Brent (UKOIL) negocia a {ukoil} e o WTI (USOIL) a {usoil}. "
                f"Nos metais preciosos, o Ouro Spot (XAU/USD) marca {xau} e a Prata (XAG/USD) {xag}, refletindo o movimento do dólar e dos yields reais."
            ),
        },
        {
            "title": "Cripto: Bitcoin e Ativos Digitais",
            "body": (
                f"O Bitcoin (BTC/USD) opera em {btc}, acompanhado por Ethereum a {eth} e Solana a {sol}. "
                + (f"Destaques cripto: {'; '.join(cr_news)}." if cr_news else "Liquidez e apetite institucional acompanham a trajetória dos juros americanos.")
            ),
        },
    ]

    picks = [
        ("DX-Y.NYB", "DXY"),
        ("EURUSD=X", "EUR/USD"),
        ("USDBRL=X", "USD/BRL"),
        ("US500", "US500"),
        ("US100", "US100"),
        ("^BVSP", "IBOV"),
        ("DI1F33", "DI33"),
        ("XAUUSD", "XAU/USD"),
        ("UKOIL", "Brent"),
        ("BTCUSD", "BTC/USD"),
    ]
    parts = []
    for sym, name in picks:
        q = quotes.get(sym)
        if q and q.get("price") is not None:
            chg = q.get("change_pct")
            chg_s = f" ({chg:+.2f}%)" if chg is not None else ""
            parts.append(f"{name} {format_price(q['price'])}{chg_s}")

    full_text = f"{heading.upper()} ({now.strftime('%d/%m/%Y %H:%M')} BRT)\n\n{lead}\n\n" + "\n\n".join(
        f"{s['title']}\n{s['body']}" for s in sections
    )

    return {
        "kind": kind,
        "date_str": now.strftime("%d/%m/%Y %H:%M"),
        "heading": heading,
        "summary_line": f"{heading} — {lead[:155]}...",
        "lead": lead,
        "sections": sections,
        "tickers": parts,
        "full_text": full_text,
    }


def fetch_economic_calendar(force: bool = False) -> list[dict]:
    now = time.time()
    with cal_lock:
        if not force and cal_cache["items"] and (now - cal_cache["ts"]) < CAL_TTL_SEC:
            return cal_cache["items"]

    req = urllib.request.Request(
        "https://nfs.faireconomy.media/ff_calendar_thisweek.json",
        headers={"User-Agent": f"Mozilla/5.0 AlertaMercado/{APP_VERSION}"},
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
    if not cfg["cal_alert_high"]:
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
                    already = conn.execute("SELECT 1 FROM sent_events WHERE key = ?", (ev["id"],)).fetchone()
                finally:
                    conn.close()
            if already:
                continue

            mins = max(1, int(diff // 60))
            msg = f"{ev['country']} em ~{mins} min ({ev['time_hm']} BRT): {ev['title']} | Prev: {ev['forecast']}"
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
            add_log("INFO", f"Agenda Alto Impacto: {msg}")
            trigger_pc_native_alert("Agenda Alto Impacto", msg, play_sound=cfg["pc_siren_enabled"])
            if cfg["ntfy_topic"]:
                send_ntfy_push(cfg["ntfy_topic"], f"Agenda {ev['country']}", msg, priority="high")
            broadcast_sse("alert_trigger", {"kind": "calendar", "label": ev["title"], "message": msg})
    return {"checked": len(events), "sent": sent}


def check_news_alerts(force_refresh: bool = False) -> dict:
    cfg = get_config()
    with db_lock:
        conn = get_conn()
        try:
            keywords = [dict(r) for r in conn.execute("SELECT * FROM news_alerts WHERE active = 1").fetchall()]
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
                already = conn.execute("SELECT 1 FROM sent_news WHERE hash = ?", (item["hash"],)).fetchone()
            finally:
                conn.close()

        if already:
            continue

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
        add_log("INFO", f"Alerta Noticia ({matched_kw}): {item['title'][:85]}")
        trigger_pc_native_alert(f"Noticia: {matched_kw}", item["title"], play_sound=cfg["pc_siren_enabled"])
        if cfg["ntfy_topic"]:
            send_ntfy_push(cfg["ntfy_topic"], f"Noticia: {matched_kw}", f"{item['title']}\n{item['link']}", priority="high")
        broadcast_sse("alert_trigger", {"kind": "news", "label": matched_kw, "message": item["title"]})

    return {"checked": len(news_items), "sent": sent_count}


def _get_cached_or_fetch_price(symbol: str, source: str) -> float:
    sym = symbol.strip().upper()
    src = detect_source(sym, source)
    with cache_lock:
        entry = quote_cache.get((sym, src))
        if entry and (time.time() - entry["ts"]) < 3.0 and entry["data"].get("price") is not None:
            return float(entry["data"]["price"])
    return fetch_quote(sym, src, use_cache=False)["price"]


def run_check_cycle() -> dict:
    cfg = get_config()
    with db_lock:
        conn = get_conn()
        try:
            active_alerts = [dict(r) for r in conn.execute("SELECT * FROM alerts WHERE active = 1 ORDER BY id DESC").fetchall()]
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
        key = (alert["symbol"].upper(), alert["source"])
        if key not in cache and key not in errors:
            try:
                cache[key] = _get_cached_or_fetch_price(alert["symbol"], alert["source"])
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
            can_notify = (alert["mode"] == "once") or ((now_ts - last_sent) >= cooldown_sec)
            if can_notify:
                triggered_count += 1
                update_fields["triggered_at"] = now_str
                update_fields["last_notified_ts"] = now_ts
                if alert["mode"] == "once":
                    update_fields["active"] = 0

                arrow = "SUBIU ACIMA" if cond == ">=" else "CAIU ABAIXO"
                title = f"ALERTA: {alert['label']} ({alert['symbol']})"
                body = f"Preco: {format_price(price)} | Alvo: {cond} {format_price(target)} ({arrow})"
                if alert.get("notes"):
                    body += f" | {alert['notes']}"

                add_log("INFO", f"DISPARO SIRENE: {alert['symbol']} @ {format_price(price)} ({cond} {format_price(target)}).")
                trigger_pc_native_alert(title, body, play_sound=cfg["pc_siren_enabled"])
                if cfg["ntfy_topic"]:
                    threading.Thread(
                        target=send_ntfy_push,
                        args=(cfg["ntfy_topic"], title, body, "urgent"),
                        daemon=True,
                    ).start()
                broadcast_sse(
                    "alert_trigger",
                    {
                        "kind": "price",
                        "id": alert["id"],
                        "symbol": alert["symbol"],
                        "label": alert["label"],
                        "price": price,
                        "condition": cond,
                        "target_price": target,
                        "triggered_at": now_str,
                        "message": f"{alert['label']} atingiu {format_price(price)} ({cond} {format_price(target)})",
                    },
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


CTRADER_STATUS: dict[str, object] = {
    "sdk_installed": False,
    "connected": False,
    "account_id": None,
    "subscribed": 0,
    "message": "Aguardando credenciais cTrader",
}
_CTRADER_CLIENT = None
_CTRADER_LOCK = threading.Lock()
_CTRADER_REACTOR_STARTED = False

CTRADER_ALIASES = {
    "NAS100": ["NAS100", "USTEC", "US100", "NDX100"],
    "US500": ["US500", "SPX500"],
    "US30": ["US30", "DJ30", "WS30"],
    "US2000": ["US2000", "RUT"],
    "GER40": ["GER40", "DE40", "DAX40"],
    "UK100": ["UK100", "FTSE100"],
    "EUSTX50": ["EUSTX50", "EU50", "STOXX50"],
    "HK50": ["HK50", "HSI50"],
    "JPN225": ["JPN225", "JP225", "NIKKEI225"],
    "XTIUSD": ["XTIUSD", "USOIL", "WTI"],
    "XBRUSD": ["XBRUSD", "UKOIL", "BRENT"],
}


def get_ctrader_status() -> dict:
    with _CTRADER_LOCK:
        return dict(CTRADER_STATUS)


def _start_ctrader_client(cfg: dict) -> None:
    global _CTRADER_CLIENT, _CTRADER_REACTOR_STARTED
    try:
        from ctrader_open_api import Client, Protobuf, TcpProtocol, EndPoints
        from ctrader_open_api.messages.OpenApiCommonMessages_pb2 import ProtoHeartbeatEvent
        from ctrader_open_api.messages.OpenApiMessages_pb2 import (
            ProtoOAApplicationAuthReq,
            ProtoOAApplicationAuthRes,
            ProtoOAGetAccountListByAccessTokenReq,
            ProtoOAGetAccountListByAccessTokenRes,
            ProtoOAAccountAuthReq,
            ProtoOAAccountAuthRes,
            ProtoOASymbolsListReq,
            ProtoOASymbolsListRes,
            ProtoOASubscribeSpotsReq,
            ProtoOASubscribeSpotsRes,
            ProtoOASpotEvent,
            ProtoOAErrorRes,
        )
        from twisted.internet import reactor
    except ImportError:
        with _CTRADER_LOCK:
            CTRADER_STATUS.update({"sdk_installed": False, "connected": False, "message": "Pacote ctrader-open-api nao instalado"})
        return

    with _CTRADER_LOCK:
        CTRADER_STATUS["sdk_installed"] = True

    cid = cfg.get("ctrader_client_id", "").strip()
    csec = cfg.get("ctrader_client_secret", "").strip()
    tok = cfg.get("ctrader_access_token", "").strip()
    if not (cid and csec and tok):
        with _CTRADER_LOCK:
            CTRADER_STATUS.update({"connected": False, "subscribed": 0, "message": "Preencha Client ID, Secret e Access Token"})
        return

    env = cfg.get("ctrader_env", "live").lower()
    host = EndPoints.PROTOBUF_DEMO_HOST if env == "demo" else EndPoints.PROTOBUF_LIVE_HOST
    acc_id_cfg = int(cfg["ctrader_account_id"]) if cfg.get("ctrader_account_id") else None

    state = {"account_id": acc_id_cfg, "id_to_sym": {}, "digits": {}}
    client = Client(host, EndPoints.PROTOBUF_PORT, TcpProtocol)

    def _on_err(failure):
        add_log("WARN", f"cTrader erro: {failure}")

    def _send_account_auth(aid: int):
        state["account_id"] = aid
        req = ProtoOAAccountAuthReq()
        req.ctidTraderAccountId = aid
        req.accessToken = tok
        d = client.send(req)
        d.addErrback(_on_err)

    def _connected(cli):
        with _CTRADER_LOCK:
            CTRADER_STATUS.update({"connected": False, "message": f"Conectado ({env}), autenticando app..."})
        req = ProtoOAApplicationAuthReq()
        req.clientId = cid
        req.clientSecret = csec
        d = cli.send(req)
        d.addErrback(_on_err)

    def _disconnected(cli, reason):
        with _CTRADER_LOCK:
            CTRADER_STATUS.update({"connected": False, "subscribed": 0, "message": f"Desconectado: {reason}"})

    def _on_message(cli, message):
        pt = message.payloadType
        if pt in (ProtoHeartbeatEvent().payloadType, ProtoOASubscribeSpotsRes().payloadType):
            return
        payload = Protobuf.extract(message)
        if pt == ProtoOAErrorRes().payloadType:
            msg_err = f"{getattr(payload, 'errorCode', '')}: {getattr(payload, 'description', '')}"
            with _CTRADER_LOCK:
                CTRADER_STATUS["message"] = f"Erro cTrader: {msg_err}"
            add_log("WARN", f"cTrader API: {msg_err}")
            return
        if pt == ProtoOAApplicationAuthRes().payloadType:
            if state["account_id"]:
                _send_account_auth(state["account_id"])
            else:
                req = ProtoOAGetAccountListByAccessTokenReq()
                req.accessToken = tok
                d = cli.send(req)
                d.addErrback(_on_err)
        elif pt == ProtoOAGetAccountListByAccessTokenRes().payloadType:
            accs = list(getattr(payload, "ctidTraderAccount", []))
            if not accs:
                with _CTRADER_LOCK:
                    CTRADER_STATUS["message"] = "Nenhuma conta encontrada para este Access Token"
                return
            chosen = next((a for a in accs if getattr(a, "isLive", False) == (env == "live")), accs[0])
            _send_account_auth(int(chosen.ctidTraderAccountId))
        elif pt == ProtoOAAccountAuthRes().payloadType:
            with _CTRADER_LOCK:
                CTRADER_STATUS.update({"connected": True, "account_id": state["account_id"], "message": f"Conta #{state['account_id']} autenticada, listando simbolos..."})
            req = ProtoOASymbolsListReq()
            req.ctidTraderAccountId = state["account_id"]
            req.includeArchivedSymbols = False
            d = cli.send(req)
            d.addErrback(_on_err)
        elif pt == ProtoOASymbolsListRes().payloadType:
            by_name = {s.symbolName.upper(): s for s in getattr(payload, "symbol", [])}
            wanted = [w[0].upper() for w in DEFAULT_WATCHLIST if w[3] == "ctrader"]
            sub_ids = []
            for w_sym in wanted:
                candidates = CTRADER_ALIASES.get(w_sym, [w_sym])
                match = None
                for c in candidates:
                    if c.upper() in by_name:
                        match = by_name[c.upper()]
                        break
                if match:
                    sid = int(match.symbolId)
                    state["id_to_sym"][sid] = w_sym
                    state["digits"][sid] = int(getattr(match, "digits", 5) or 5)
                    sub_ids.append(sid)
            if sub_ids:
                req = ProtoOASubscribeSpotsReq()
                req.ctidTraderAccountId = state["account_id"]
                req.symbolId.extend(sub_ids)
                req.subscribeToSpotTimestamp = True
                d = cli.send(req)
                d.addErrback(_on_err)
            with _CTRADER_LOCK:
                CTRADER_STATUS.update({"connected": True, "subscribed": len(sub_ids), "message": f"Tempo Real Pepperstone ativo ({len(sub_ids)}/{len(wanted)} ativos)"})
            add_log("INFO", f"cTrader Pepperstone conectada: {len(sub_ids)} ativos assinados em tempo real.")
        elif pt == ProtoOASpotEvent().payloadType:
            sid = int(payload.symbolId)
            orig_sym = state["id_to_sym"].get(sid)
            if not orig_sym:
                return
            bid_raw = getattr(payload, "bid", 0) or 0
            ask_raw = getattr(payload, "ask", 0) or 0
            if bid_raw and ask_raw:
                price_raw = (bid_raw + ask_raw) / 2.0
            else:
                price_raw = float(bid_raw or ask_raw)
            if price_raw <= 0:
                return
            digits = min(5, max(2, state["digits"].get(sid, 5)))
            price = round(price_raw / 100000.0, digits)
            q = {
                "symbol": orig_sym,
                "source": "pepperstone",
                "price": price,
                "change_pct": None,
                "high": None,
                "low": None,
                "market_closed": False,
            }
            _store_quote(orig_sym, "ctrader", q)
            check_event.set()

    client.setConnectedCallback(_connected)
    client.setDisconnectedCallback(_disconnected)
    client.setMessageReceivedCallback(_on_message)

    def _boot_in_reactor():
        global _CTRADER_CLIENT
        if _CTRADER_CLIENT is not None:
            try:
                _CTRADER_CLIENT.stopService()
            except Exception:
                pass
        _CTRADER_CLIENT = client
        client.startService()

    if _CTRADER_REACTOR_STARTED:
        reactor.callFromThread(_boot_in_reactor)
    else:
        _CTRADER_REACTOR_STARTED = True
        def _run_reactor():
            _boot_in_reactor()
            reactor.run(installSignalHandlers=False)
        threading.Thread(target=_run_reactor, daemon=True).start()


def restart_ctrader_feed_async() -> None:
    cfg = get_config()
    threading.Thread(target=_start_ctrader_client, args=(cfg,), daemon=True).start()


def realtime_engine_loop() -> None:
    add_log("INFO", f"Motor Tempo Real {APP_VERSION} iniciado.")
    last_cal_check = 0.0
    while True:
        try:
            items = refresh_watchlist_cache()
            broadcast_sse("quotes", {"items": items, "updated_at": local_now_str()})
            run_check_cycle()
            now_ts = time.time()
            if (now_ts - last_cal_check) >= 20.0:
                check_calendar_alerts()
                last_cal_check = now_ts
        except Exception as exc:
            add_log("ERROR", f"Erro no motor tempo real: {exc}")
        check_event.wait(timeout=1.5)
        check_event.clear()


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
                            seen = conn.execute("SELECT 1 FROM sent_events WHERE key = ?", (ev_key,)).fetchone()
                        finally:
                            conn.close()
                    if not seen:
                        b = build_market_briefing(kind)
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
                        add_log("INFO", f"{b['heading']} gerado automaticamente.")
                        if cfg["ntfy_topic"]:
                            send_ntfy_push(cfg["ntfy_topic"], b["heading"], b["lead"], priority="default")
        except Exception:
            pass
        time.sleep(90)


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
        self._send_bytes(code, "application/json; charset=utf-8", raw)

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
                "name": "Alerta Mercado Pro",
                "short_name": "MercadoPro",
                "description": "Terminal CFD em tempo real, alertas com sirene, resumo institucional e agenda economica.",
                "start_url": "/",
                "scope": "/",
                "display": "standalone",
                "orientation": "portrait-primary",
                "background_color": "#0b0e14",
                "theme_color": "#0b0e14",
                "icons": [{"src": "/icon.svg", "sizes": "any", "type": "image/svg+xml", "purpose": "any maskable"}],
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
            sw = """const CACHE_NAME = 'amz-shell-v8-1';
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
  event.respondWith(fetch(event.request).catch(() => caches.match(event.request)));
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
            self._send_bytes(200, "text/html; charset=utf-8", index_file.read_bytes(), {"Cache-Control": "no-cache"})
            return

        if path.startswith("/api/") and not self._is_authorized():
            self._send_json(401, {"error": "PIN de acesso necessario", "auth_required": True})
            return

        if path == "/api/stream":
            q: queue.Queue = queue.Queue(maxsize=40)
            with sse_lock:
                sse_clients.append(q)
            try:
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Connection", "keep-alive")
                self.end_headers()
                self.wfile.write(b": connected\n\n")
                self.wfile.flush()
                while True:
                    try:
                        msg = q.get(timeout=15)
                        self.wfile.write(msg.encode("utf-8"))
                        self.wfile.flush()
                    except queue.Empty:
                        self.wfile.write(b": ping\n\n")
                        self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass
            finally:
                with sse_lock:
                    if q in sse_clients:
                        sse_clients.remove(q)
            return

        if path == "/api/status":
            cfg = get_config()
            with db_lock:
                conn = get_conn()
                try:
                    alerts = [dict(r) for r in conn.execute("SELECT * FROM alerts ORDER BY active DESC, id DESC").fetchall()]
                    news_alerts = [dict(r) for r in conn.execute("SELECT * FROM news_alerts ORDER BY id DESC").fetchall()]
                    logs = [dict(r) for r in conn.execute("SELECT * FROM logs ORDER BY id DESC LIMIT 35").fetchall()]
                finally:
                    conn.close()
            lan_ip = get_local_ip()
            self._send_json(
                200,
                {
                    "version": APP_VERSION,
                    "config": {**cfg, "ctrader_client_secret": "******" if cfg.get("ctrader_client_secret") else "", "ctrader_access_token": "******" if cfg.get("ctrader_access_token") else ""},
                    "ctrader_status": get_ctrader_status(),
                    "alerts": alerts,
                    "news_alerts": news_alerts,
                    "logs": logs,
                    "server_time": local_now_str(),
                    "mobile_url": f"http://{lan_ip}:{PORT}",
                },
            )
            return

        if path == "/api/watchlist":
            items = fetch_watchlist_quotes()
            self._send_json(200, {"items": items, "updated_at": local_now_str()})
            return

        if path == "/api/news":
            qs = urllib.parse.parse_qs(parsed.query)
            kind = (qs.get("kind", [""])[0]).strip().lower() or None
            items = fetch_all_news(force=False)
            briefing = build_market_briefing(kind)
            self._send_json(200, {"items": items, "briefing": briefing, "updated_at": local_now_str()})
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
                    news_alerts = [dict(r) for r in conn.execute("SELECT keyword, active, created_at FROM news_alerts").fetchall()]
                finally:
                    conn.close()
            self._send_json(
                200,
                {
                    "version": APP_VERSION,
                    "exported_at": local_now_str(),
                    "config": cfg,
                    "alerts": alerts,
                    "news_alerts": news_alerts,
                },
            )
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
                add_log("INFO", "Backup restaurado com sucesso.")
                self._send_json(200, {"ok": True})
            except Exception as exc:
                self._send_json(400, {"error": f"Falha ao restaurar backup: {exc}"})
            return

        if path == "/api/config":
            cfg = save_config(body)
            add_log("INFO", "Configuracoes atualizadas.")
            self._send_json(200, {"ok": True, "config": cfg})
            return

        if path == "/api/test-siren":
            cfg = get_config()
            trigger_pc_native_alert("Teste de Sirene", f"Alerta Mercado {APP_VERSION} operando no PC!", play_sound=cfg["pc_siren_enabled"])
            ntfy_ok, ntfy_msg = (False, "Topico ntfy vazio")
            if body.get("ntfy_topic") or cfg["ntfy_topic"]:
                ntfy_ok, ntfy_msg = send_ntfy_push(
                    body.get("ntfy_topic") or cfg["ntfy_topic"],
                    "Teste de Sirene",
                    f"Push funcionando ({local_now_str()})!",
                    priority="urgent",
                )
            add_log("INFO", f"Teste de sirene executado. ntfy: {ntfy_msg}")
            self._send_json(200, {"ok": True, "ntfy_ok": ntfy_ok, "message": ntfy_msg})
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

            add_log("INFO", f"Alerta criado: {symbol} {condition} {format_price(target_price)} ({mode}).")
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
    ensure_siren_wav()
    restart_ctrader_feed_async()
    threading.Thread(target=realtime_engine_loop, daemon=True).start()
    threading.Thread(target=news_and_briefing_loop, daemon=True).start()
    threading.Thread(target=calendar_warmer_loop, daemon=True).start()

    class QuietThreadingHTTPServer(ThreadingHTTPServer):
        def handle_error(self, request, client_address) -> None:
            exc = sys.exc_info()[1]
            if isinstance(exc, (BrokenPipeError, ConnectionResetError, ConnectionAbortedError)):
                return
            super().handle_error(request, client_address)

    server = QuietThreadingHTTPServer(("0.0.0.0", PORT), AppHandler)
    lan_ip = get_local_ip()
    print("=" * 60)
    print(f"  ALERTA MERCADO PRO {APP_VERSION} - TERMINAL ONLINE (SSE)")
    print(f"  No PC:       http://localhost:{PORT}")
    print(f"  No Telefone: http://{lan_ip}:{PORT} (mesmo Wi-Fi)")
    print("=" * 60)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nEncerrando Alerta Mercado Pro...")
        server.server_close()


if __name__ == "__main__":
    main()
