#!/usr/bin/env bash
set -e

cd "$(dirname "$0")"

if ! command -v python3 >/dev/null 2>&1; then
  echo "Erro: python3 nao encontrado. Instale com: sudo apt install python3"
  exit 1
fi

PORT="${PORT:-8080}"
echo "Iniciando Alerta Mercado Zap na porta $PORT..."
echo "Abra no navegador: http://localhost:$PORT"
exec python3 app.py
