# Truco Online

Truco paulista para quatro pessoas, em duplas, direto no navegador. Visual em pixels, para celular, tablet e computador.

## O que tem

- **Partida online:** o site junta quatro jogadores. Se a mesa não encher em 45 segundos, bots completam.
- **Só com bots:** começa na hora, você e três bots.
- **Chat:** com a mesa toda (Global) ou só com a sua dupla, até 250 caracteres por mensagem.
- **Tutorial:** explica as regras para quem nunca jogou.

O truco mineiro ainda não está disponível.

## Privacidade

Não há cadastro nem banco de dados. Cada pessoa recebe um código temporário, como `#S556F3`. Códigos, mesas e mensagens ficam só na memória do servidor e somem no fim da sessão.

## Rodar no computador

Testado com Python 3.13.

```bash
pip install -r requirements.txt
```

```bash
python main.py
```

Abra <http://localhost:8080>. Para usar outra porta, defina a variável `PORT`.

Para testar as regras do jogo:

```bash
python main.py --selftest
```

## Publicar no Railway

1. No Railway, crie um projeto a partir deste repositório do GitHub e escolha a branch `main`.
2. Espere o deploy terminar. O `railway.toml` já define o comando de início e a verificação de saúde (`/healthz`).
3. Nas configurações de rede do serviço, gere um domínio público e abra o endereço.

Não é preciso criar variáveis: o Railway define a `PORT` sozinho.

**Use apenas uma instância.** As mesas ficam na memória, então jogadores em instâncias diferentes não se encontrariam. Pelo mesmo motivo, cada novo deploy ou reinício encerra as partidas em andamento.

## Arquivos

| Arquivo | Função |
| --- | --- |
| `main.py` | O jogo inteiro: regras, bots, servidor e página |
| `requirements.txt` | Dependência do projeto (`aiohttp`) |
| `railway.toml` | Configuração do deploy |
| `logo.png` | Logo em 1024×1024, com fundo transparente |

Os tempos e limites (vez, resposta ao truco, espera por bots, tamanho das mensagens) ficam no começo do `main.py`.
