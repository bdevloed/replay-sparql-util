#!/usr/bin/env python3
"""Replay SPARQL queries logged in an Elasticsearch http-log index against a
SPARQL endpoint, sequentially and in original order, with timing statistics.

The script fetches all logged HTTP requests that:
  * come from the configured docker compose service
    (``fields.compose_service``, default ``virtuoso``),
  * carry a SPARQL query in ``http.request.sparql`` or ``url.query``,
  * started (``event.start``) no later than the moment this script started,
    and, when ``--from`` is given, no earlier than that timestamp.

Requests are read from ``--index``, defaulting to the most recent index
found in Elasticsearch with prefix ``http-log-``.

Queries are replayed one by one, ordered by ``event.start``, against the
configured SPARQL endpoint (default ``http://virtuoso:8890/sparql``).
Requests that start with a SPARQL query form (SELECT/ASK/CONSTRUCT/DESCRIBE)
are sent as ``query=`` POSTs, updates (INSERT/DELETE/... and WITH-lead
updates) as ``update=`` POSTs.

At the end the script reports, per kind (SELECT and UPDATE): number of
queries, total duration, min, max, average duration and the 10 longest
requests.
"""

import argparse
import heapq
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

SELECT_KEYWORDS = {"select", "ask", "construct", "describe"}
UPDATE_KEYWORDS = {"insert", "delete", "clear", "drop", "load", "copy",
                   "move", "add", "create", "with"}

RELATIVE_FROM_RE = re.compile(r"^(\d+)([smhdw])$", re.IGNORECASE)
RELATIVE_FROM_UNITS = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}

COMMENT_RE = re.compile(r"(?m)^[ \t]*#[^\n]*\n?")
PROLOGUE_RE = re.compile(r"(?is)\s*(?:BASE\s*<[^>]*>|PREFIX\s+\S*[ \t]*<[^>]*>)\s*")
FIRST_KEYWORD_RE = re.compile(r"\s*([A-Za-z]+)")


def classify(sparql):
    q = COMMENT_RE.sub("", sparql)
    while True:
        m = PROLOGUE_RE.match(q)
        if not m:
            break
        q = q[m.end():]
    m = FIRST_KEYWORD_RE.match(q)
    if not m:
        return "other"
    keyword = m.group(1).lower()
    if keyword in UPDATE_KEYWORDS:
        return "update"
    if keyword in SELECT_KEYWORDS:
        return "select"
    return "other"


def es_json(es_url, method, path, body=None, params=None):
    url = es_url + path
    if params:
        url += "?" + urllib.parse.urlencode(params)
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    if data is not None:
        req.add_header("Content-Type", "application/json")
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode())


def extract_sparql(src):
    """Extract the SPARQL query from a record, looking at
    ``http.request.sparql`` and ``url.query``."""
    request = src.get("http", {}).get("request", {})
    sparql = request.get("sparql") if isinstance(request, dict) else None
    if isinstance(sparql, list):
        sparql = "\n".join(part for part in sparql
                           if isinstance(part, str))
    elif isinstance(sparql, dict):
        # packetbeat sometimes logs the SPARQL as {content: ..., bytes: ...}
        sparql = sparql.get("content")
    if not sparql or not sparql.strip():
        query_string = src.get("url", {}).get("query")
        if isinstance(query_string, str) and query_string.strip():
            parsed = urllib.parse.parse_qs(query_string)
            for key in ("query", "update"):
                if key in parsed:
                    query_string = parsed[key][0]
                    break
            sparql = query_string
    return sparql


def fetch_queries(es_url, index, service, cutoff_iso, page_size, from_iso=None):
    pit_id = es_json(es_url, "POST", f"/{index}/_pit",
                     params={"keep_alive": "10m"})["id"]
    event_start_range = {"lte": cutoff_iso}
    if from_iso:
        event_start_range["gte"] = from_iso
    records = []
    search_after = None
    try:
        while True:
            body = {
                "size": page_size,
                "pit": {"id": pit_id, "keep_alive": "10m"},
                "query": {"bool": {
                    "filter": [
                        {"term": {"fields.compose_service.keyword": service}},
                        {"range": {"event.start": event_start_range}},
                    ],
                    "minimum_should_match": 1,
                    "should": [
                        {"exists": {"field": "http.request.sparql"}},
                        {"exists": {"field": "url.query"}},
                    ],
                }},
                "sort": [{"event.start": "asc"}, {"_shard_doc": "asc"}],
                "_source": ["event.start", "http.request.method",
                            "http.request.sparql", "url.query"],
            }
            if search_after is not None:
                body["search_after"] = search_after
            resp = es_json(es_url, "POST", "/_search", body=body)
            hits = resp["hits"]["hits"]
            if not hits:
                break
            for hit in hits:
                src = hit["_source"]
                sparql = extract_sparql(src)
                records.append({
                    "_id": hit["_id"],
                    "event_start": src.get("event", {}).get("start"),
                    "method": src.get("http", {}).get("request", {}).get("method"),
                    "sparql": sparql,
                })
            search_after = hits[-1]["sort"]
    finally:
        try:
            es_json(es_url, "DELETE", "/_pit", body={"id": pit_id})
        except Exception:
            pass
    return records


def replay_query(target, sparql, kind, timeout, access_token=None):
    if kind == "update":
        params = {"update": sparql}
        accept = "*/*"
    else:
        params = {"query": sparql}
        accept = "application/sparql-results+json"
    req = urllib.request.Request(
        target, data=urllib.parse.urlencode(params).encode(), method="POST")
    req.add_header("Content-Type", "application/x-www-form-urlencoded")
    req.add_header("Accept", accept)
    if access_token:
        req.add_header("Authorization", f"Bearer {access_token}")
    start = time.perf_counter()
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            resp.read()
            status, error = resp.status, None
    except urllib.error.HTTPError as exc:
        try:
            detail = exc.read().decode("utf-8", "replace")
        except Exception:
            detail = ""
        status, error = exc.code, summarize(detail, 2000)
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        status, error = None, str(exc)
    duration = time.perf_counter() - start
    return duration, status, error


def find_default_index(es_url):
    result = es_json(es_url, "GET", "/_cat/indices",
                     params={"format": "json", "h": "index,creation.date"})
    indices = [(entry.get("creation.date") or "", entry["index"])
               for entry in result
               if entry.get("index", "").startswith("http-log-")]
    if not indices:
        sys.exit(f"No index with prefix 'http-log-' found in {es_url}")
    # Most recent index: by creation date if reported, else lexicographically
    # last (index names typically end with a timestamp/date).
    return sorted(indices, key=lambda x: (x[0], x[1]))[-1][1]


def parse_from_timestamp(value, now):
    m = RELATIVE_FROM_RE.match(value)
    if m:
        return now - timedelta(seconds=int(m.group(1))
                               * RELATIVE_FROM_UNITS[m.group(2).lower()])
    try:
        parsed = datetime.fromisoformat(value)
    except ValueError:
        sys.exit(f"Invalid --from timestamp {value!r}: expected an ISO 8601 "
                 "timestamp (e.g. 2026-09-29T11:55:01) or a relative "
                 "offset back from now (e.g. 1h, 30m, 2d)")
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed


def iso_millis(dt):
    return dt.astimezone(timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%S.%f")[:-3] + "Z"


def summarize(text, limit=200):
    text = " ".join(text.split())
    return text[:limit]


def fmt_duration(seconds):
    return f"{seconds * 1000:.1f} ms"


def print_kind_report(name, records, preview_length):
    print(f"\n{name} queries: {len(records)}")
    if not records:
        print("  (none)")
        return
    durations = [r["duration"] for r in records]
    errors = [r for r in records if r["error"]]
    print(f"  total duration : {fmt_duration(sum(durations))}")
    print(f"  min duration   : {fmt_duration(min(durations))}")
    print(f"  max duration   : {fmt_duration(max(durations))}")
    print(f"  avg duration   : {fmt_duration(sum(durations) / len(durations))}")
    print(f"  errors         : {len(errors)}")
    print("  10 longest requests:")
    top = heapq.nlargest(10, records, key=lambda r: r["duration"])
    for i, r in enumerate(top, 1):
        status = str(r["status"]) if r["status"] is not None else "ERR"
        marker = "" if not r["error"] else " [ERROR]"
        preview = summarize(r["sparql"], preview_length)
        print(f"    {i:2}. {fmt_duration(r['duration']):>12}  "
              f"{r['event_start']}  [{status}]{marker}  {r['_id']}  {preview}")
    for r in errors[:5]:
        print(f"    error detail: [{r['status']}] "
              f"{summarize(r['error'], preview_length)}")
        print(f"                 _id: {r['_id']}  "
              f"query: {summarize(r['sparql'], preview_length)}")


def parse_args():
    parser = argparse.ArgumentParser(
        description="Replay SPARQL queries from an Elasticsearch http-log "
                    "index against a SPARQL endpoint, sequentially, with "
                    "timing statistics per query kind.")
    parser.add_argument("--es", default="http://elasticsearch:9200",
                        help="Elasticsearch base URL "
                             "(default: http://elasticsearch:9200)")
    parser.add_argument("--index", default=None,
                        help="Elasticsearch index to read (default: the "
                             "most recent index found with prefix "
                             "'http-log-')")
    parser.add_argument("--service", default="virtuoso",
                        help="Value of fields.compose_service to select "
                             "(default: virtuoso)")
    parser.add_argument("--from", dest="from_timestamp", default=None,
                        metavar="TIMESTAMP",
                        help="Only replay requests with event.start >= "
                             "TIMESTAMP: an ISO 8601 timestamp (e.g. "
                             "2026-09-29T11:55:01) or a relative offset "
                             "back from now (e.g. 1h, 30m, 2d) "
                             "(default: no lower bound)")
    parser.add_argument("--target", default="http://virtuoso:8890/sparql",
                        help="SPARQL endpoint to replay against "
                             "(default: http://virtuoso:8890/sparql)")
    parser.add_argument("--access-token", default=None,
                        help="Access token to send as a Bearer token in the "
                             "Authorization header with every query sent "
                             "to the SPARQL endpoint (e.g. required by "
                             "QLever)")
    parser.add_argument("--page-size", type=int, default=1000,
                        help="Elasticsearch page size while fetching "
                             "(default: 1000)")
    parser.add_argument("--limit", type=int, default=None,
                        help="Replay only the first N queries (testing)")
    parser.add_argument("--timeout", type=float, default=300,
                        help="Per-request timeout in seconds (default: 300)")
    parser.add_argument("--progress-every", type=int, default=1000,
                        help="Print a progress line every N replayed queries "
                             "(default: 1000)")
    parser.add_argument("--query-preview-length", type=int, default=350,
                        help="Number of characters to show when printing a "
                             "query or error detail, for both the longest "
                             "requests and the errors "
                             "(default: 350)")
    parser.add_argument("--results-file", default=None,
                        help="Optional JSONL file to write per-query timing "
                             "records as the replay goes")
    return parser.parse_args()


def main():
    args = parse_args()
    cutoff = datetime.now(timezone.utc)
    cutoff_iso = iso_millis(cutoff)

    index = args.index
    if index is None:
        index = find_default_index(args.es)
        print(f"No --index given; using most recent index found with "
              f"prefix 'http-log-': {index}", flush=True)

    from_iso = None
    if args.from_timestamp:
        parsed_from = parse_from_timestamp(args.from_timestamp, cutoff)
        from_iso = iso_millis(parsed_from)
        if parsed_from > cutoff:
            print(f"Warning: --from {args.from_timestamp} ({from_iso}) is "
                  f"after the cutoff {cutoff_iso}; no requests will "
                  "match.", flush=True)

    bounds = f"event.start <= {cutoff_iso}"
    if from_iso:
        bounds += f" and event.start >= {from_iso}"
    print(f"Fetching requests to service '{args.service}' from "
          f"{args.es}/{index} with {bounds} ...", flush=True)
    queries = fetch_queries(args.es, index, args.service, cutoff_iso,
                            args.page_size, from_iso=from_iso)
    print(f"Fetched {len(queries)} requests with a SPARQL query.", flush=True)

    if args.limit is not None:
        queries = queries[:args.limit]
        print(f"Limiting replay to the first {len(queries)} queries.",
              flush=True)

    duration, status, error = replay_query(args.target, "SELECT * WHERE {} LIMIT 1",
                                           "select", args.timeout,
                                           access_token=args.access_token)
    if error or status is None or not 200 <= status < 300:
        sys.exit(f"Cannot reach SPARQL endpoint {args.target}: "
                 f"{error or status}")

    results_file = None
    if args.results_file:
        results_file = open(args.results_file, "w", encoding="utf-8")

    stats = {"select": [], "update": [], "other": []}
    kind_counts = {"select": 0, "update": 0, "other": 0}
    error_count = 0
    replay_start = time.perf_counter()

    for seq, query in enumerate(queries, 1):
        kind = classify(query["sparql"])
        duration, status, error = replay_query(args.target, query["sparql"],
                                               kind, args.timeout,
                                               access_token=args.access_token)
        record = {
            "seq": seq,
            "_id": query["_id"],
            "event_start": query["event_start"],
            "original_method": query["method"],
            "kind": kind,
            "duration": duration,
            "status": status,
            "error": error,
            "sparql": query["sparql"],
        }
        stats[kind].append(record)
        kind_counts[kind] += 1
        if error:
            error_count += 1
        if results_file:
            out = dict(record)
            out["duration_ms"] = round(out.pop("duration") * 1000, 3)
            results_file.write(json.dumps(out) + "\n")
        if seq % args.progress_every == 0:
            elapsed = time.perf_counter() - replay_start
            print(f"[{seq}/{len(queries)}] select={kind_counts['select']} "
                  f"update={kind_counts['update']} "
                  f"other={kind_counts['other']} errors={error_count} "
                  f"elapsed={elapsed:.1f}s last={fmt_duration(duration)}",
                  flush=True)

    wall_time = time.perf_counter() - replay_start
    if results_file:
        results_file.close()

    print(f"\nSPARQL replay report")
    print(f"====================")
    print(f"Elasticsearch : {args.es}/{index} (service: {args.service})")
    if from_iso:
        print(f"From          : {from_iso}")
    print(f"Replay target : {args.target}")
    print(f"Cutoff        : {cutoff_iso}")
    print(f"Queries       : {len(queries)} replayed sequentially "
          f"(ordered by event.start)")
    print(f"Errors        : {error_count}")
    print(f"Wall time     : {wall_time:.1f} s")
    for kind in ("select", "update", "other"):
        print_kind_report(kind.upper(), stats[kind],
                          args.query_preview_length)
    if args.results_file:
        print(f"\nPer-query timing records written to {args.results_file}")


if __name__ == "__main__":
    main()
