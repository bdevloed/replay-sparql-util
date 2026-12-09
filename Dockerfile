FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1

WORKDIR /app

COPY replay_sparql.py answers.py compare_results.py scope.py /app/

ENTRYPOINT ["python3", "/app/replay_sparql.py"]
