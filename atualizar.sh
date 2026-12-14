#!/usr/bin/env bash
set -e

cd "$(dirname "$0")"
PARENT_DIR="$(dirname "$PWD")"

echo "Procurando pacote de atualizacao mais recente..."
LATEST_ZIP="$(ls -t   "$HOME/Documentos"/alerta_mercado_zap*.zip   "$HOME/Downloads"/alerta_mercado_zap*.zip   "/sdcard/Download"/alerta_mercado_zap*.zip   "$HOME/storage/downloads"/alerta_mercado_zap*.zip   2>/dev/null | head -n 1 || true)"

if [ -z "$LATEST_ZIP" ]; then
  echo "Nenhum arquivo alerta_mercado_zap*.zip encontrado em ~/Documentos, ~/Downloads ou /sdcard/Download."
  exit 1
fi

echo "Atualizando a partir de: $LATEST_ZIP"
pkill -f "python3 app.py" || true
sleep 1

if [ -f "alerts.db" ]; then
  cp alerts.db alerts.db.bak
  echo "Backup de alerts.db criado."
fi

unzip -o "$LATEST_ZIP" -d "$PARENT_DIR"
chmod +x iniciar.sh atualizar.sh

echo "Atualizacao concluida preservando seus alertas! Iniciando..."
exec ./iniciar.sh
