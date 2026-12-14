# Como colocar o Alerta Mercado Zap v7.0 na Nuvem Grátis (100% pelo Celular)

Rodar na nuvem deixa o app **muito mais rápido** (internet de datacenter), **sem travar no Termux** e **funcionando 24h** para enviar alertas no WhatsApp mesmo com o telefone desligado.

## Passo a passo (3 minutos, grátis no Render.com)
1. Crie uma conta gratuita no **GitHub.com** pelo navegador do celular.
2. Crie um repositório novo (ex: `alerta-mercado-zap`) e envie os arquivos desta pasta (ou suba pelo app GitHub / navegador).
3. Acesse **render.com** pelo celular, entre com sua conta do GitHub e toque em **New -> Blueprint** (ou **Web Service**).
4. Selecione o repositório `alerta-mercado-zap` — o Render já lê automaticamente o arquivo `render.yaml` (Python 3, zero dependências, porta automática, healthcheck `/health`).
5. *(Opcional)* Em **Environment Variables**, adicione `ACCESS_PIN` (ex: `1234`) para proteger seu terminal com senha.
6. Aguarde ~1 minuto até aparecer **Live** e o seu link `https://alerta-mercado-zap.onrender.com`.
7. Abra esse link no Chrome ou Safari do celular e toque em **Instalar App**!

## Dica para nunca dormir no plano gratuito
Crie um monitor gratuito no **uptimerobot.com** apontando para `https://SEU-APP.onrender.com/health` a cada 5 minutos. Assim o servidor fica ativo 24h por dia e seus alertas de abertura/fechamento no WhatsApp disparam no horário exato!
