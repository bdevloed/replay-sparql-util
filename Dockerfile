FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1

WORKDIR /app

COPY replay_sparql.py /app/replay_sparql.py

ENTRYPOINT ["python3", "/app/replay_sparql.py"]
