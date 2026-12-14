# Alerta Mercado Zap v6.0 (Mobile SaaS & PWA)

Terminal financeiro com cotações em tempo real (Futuros/Forex/Cripto), Resumo do Dia, Notícias traduzidas automaticamente para português, Agenda Econômica e alertas no WhatsApp (CallMeBot).

## 1. Rodar direto no Android (Termux, sem PC)
1. Instale o **Termux** (via F-Droid ou GitHub).
2. No Termux, rode:
   ```bash
   pkg update && pkg install python unzip -y
   cd ~/storage/downloads
   unzip -o alerta_mercado_zap_v6_0_saas.zip
   cd alerta_mercado_zap
   python3 app.py
   ```
3. Abra `http://localhost:8080` no Chrome do celular e toque em **Instalar App**.

## 2. Subir na Nuvem Grátis (SaaS 24h para Android e iPhone)
- O projeto já inclui `Procfile`, `render.yaml`, `Dockerfile` e `requirements.txt` (zero dependências externas).
- Suba esta pasta para um repositório no GitHub e conecte no **Render.com** ou **Koyeb** (plano gratuito).
- Opcional: configure a variável de ambiente `ACCESS_PIN` (ex: `1234`) para proteger seu terminal na nuvem com tela de login.
- Depois de publicado, abra o link `https://...` no celular e toque em **Instalar App / Adicionar à Tela Inicial**.

## 3. Rodar / Atualizar no PC Linux
```bash
cd ~/Documentos/alerta_mercado_zap && ./atualizar.sh
```
