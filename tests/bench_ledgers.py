"""What the readers cost on the same offline comments: cold, warm, and after one late edit on the oldest page.

    python3 tests/bench_ledgers.py COPY [--tools DIR] [--split N]

COPY is {"comments": {"1242": [...], "1686": [...], "3191": [...]}}, as for tests/test_coordination.py -k real_board. Keep
it outside the repository. --tools takes another version of tools/, for example from `git archive`. --split N lets a second
ledger begin with comment N of the first. `gh` is replaced: no request leaves this process, and GitHub's time is not in
the seconds."""
import argparse
import contextlib
import hashlib
import importlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

HOME = Path(__file__).resolve().parents[1]
top = argparse.ArgumentParser()
top.add_argument("copy")
top.add_argument("--tools", default=HOME / "tools")
top.add_argument("--split", type=int)
args = top.parse_args()
sys.path.insert(0, str(args.tools))
os.environ["ARCHE_GITHUB_CACHE"] = scratch = tempfile.mkdtemp()
astra, w, c, snap = (importlib.import_module(n) for n in ("astra", "astra_work", "coordination", "board_snapshot"))
astra.ROOT = HOME
c.folder = lambda: Path(scratch)
issues = {int(n): some for n, some in json.loads(Path(args.copy).read_text())["comments"].items()}
OLD, NEW = 1242, 51242
if args.split:
    issues[NEW] = [{**r, "html_url": r["html_url"].replace(f"/{OLD}#", f"/{NEW}#"), "issue_url": r["issue_url"].replace(f"/{OLD}", f"/{NEW}")}
                   for r in issues[OLD][args.split:]]
    issues[OLD] = issues[OLD][:args.split]
    astra.LEDGERS, astra.LEDGER = (OLD, NEW), NEW
seen, real = {"requests": 0, "not modified": 0, "bytes": 0}, subprocess.run


def github(path):
    where, _, query = path.partition("?")
    query = dict(q.split("=", 1) for q in query.split("&") if q)
    parts = where.split("/")[3:]
    page = int(query.get("page", 1))
    if parts == ["issues", "comments"]:
        rows = sorted((r for some in issues.values() for r in some if r["updated_at"] >= query["since"]), key=lambda r: (r["updated_at"], r["id"]))
        return rows[(page - 1) * 100:page * 100]
    some = issues[int(parts[1])]
    if len(parts) == 2:
        return {"url": f"https://api.github.com/{'/'.join(where.split('/')[:3])}/issues/{parts[1]}", "comments": len(some)}
    return [r for r in some if r["updated_at"] >= query.get("since", "")][(page - 1) * 100:page * 100]


def run(argv, *more, **options):
    if argv[0] != "gh":
        return real(argv, *more, **options)
    body = json.dumps(github(next(a for a in argv if str(a).startswith("repos/"))))
    etag = f'"{hashlib.md5(body.encode()).hexdigest()}"'
    same = f"If-None-Match: {etag}" in argv
    seen["requests"] += 1
    seen["not modified"] += same
    seen["bytes"] += 0 if same else len(body)
    out = f"HTTP/2.0 {'304 Not Modified' if same else '200 OK'}\nEtag: {etag}\nDate: {datetime.now(timezone.utc):%a, %d %b %Y %H:%M:%S} GMT\n\n" + ("" if same else body)
    text = options.get("text")
    return subprocess.CompletedProcess(argv, int(same), out if text else out.encode(), "" if text else b"")


subprocess.run = run
kept = {}


def snapshot():
    kept.update(snap.collect(kept, datetime.now(timezone.utc)))
    return {n: len(x["items"]) for n, x in kept.items()}


def facts():
    read, wanted, same = astra.ledger()
    return hashlib.sha256(json.dumps([sorted((r["unit"], r["text"], r["sha"]) for r in read), sorted(wanted), len(same)]).encode()).hexdigest()[:12]


for name, work in (("records of the controller", facts), ("coordination status", lambda: c.answer("status")["fresh"]), ("board snapshot", snapshot)):
    for moment in ("cold", "warm", "one late edit"):
        if moment == "one late edit":
            row = issues[OLD][50]
            row.update(body=row["body"] + " ", updated_at=f"{datetime.now(timezone.utc):%Y-%m-%dT%H:%M:%SZ}")
        seen.update(dict.fromkeys(seen, 0))
        start = time.perf_counter()
        with contextlib.redirect_stderr(io.StringIO()):
            found = work()
        print(f"{name:26}{moment:14}{seen['requests']:4} requests, {seen['not modified']:3} not modified, {seen['bytes'] / 1e6:6.2f} MB, "
              f"{time.perf_counter() - start:5.2f} s  {re.sub('[ {}]', '', str(found))[:70]}")
