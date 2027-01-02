"""Local monitoring snapshot only. Claim decisions always read the live board."""
import argparse
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import tempfile

import astra
from astra_work import BOARDS


def instant(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def comments(number, since=None):
    page = 1
    while True:
        path = f"issues/{number}/comments?per_page=100&page={page}"
        if since:
            path += "&since=" + since
        rows = astra.gh(path)
        for row in rows:
            yield {k: row[k] for k in ("id", "created_at", "updated_at", "html_url", "body",
                                       "author_association", "issue_url")} | {"user": row["user"]["login"]}
        if len(rows) < 100:
            return
        page += 1


def refresh(number, old, now, full=False):
    """Retain the newest edit per ID. An unexplained count means a deletion or a race."""
    stamp = now.isoformat(timespec="seconds")
    if old and not full and timedelta(0) <= now - instant(old["full"]) < timedelta(hours=6):
        since = instant(old["at"]) - timedelta(minutes=5)
        when = since.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        by_id = {c["id"]: c for c in old["items"]}
        for c in comments(number, when):
            if c["id"] not in by_id or c["updated_at"] >= by_id[c["id"]]["updated_at"]:
                by_id[c["id"]] = c
        if len(by_id) == astra.gh(f"issues/{number}")["comments"]:
            return dict(at=stamp, full=old["full"], items=[by_id[k] for k in sorted(by_id)])
    for _ in range(2):
        by_id = {c["id"]: c for c in comments(number)}
        if len(by_id) == astra.gh(f"issues/{number}")["comments"]:
            return dict(at=stamp, full=stamp, items=[by_id[k] for k in sorted(by_id)])
    raise RuntimeError(f"Unstable comment count on #{number}. Retaining previous snapshot.")


def collect(old, now, full=False):
    return {str(n): refresh(n, old.get(str(n)), now, full) for n in (*BOARDS, *astra.LEDGERS)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="reconcile every issue now")
    args = parser.parse_args()
    path = Path("build/monitor/boards.json")
    old = json.loads(path.read_text()) if path.exists() and not args.full else {}
    new = collect(old, datetime.now(timezone.utc), args.full)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as tmp:
        json.dump(new, tmp)
    Path(tmp.name).replace(path)
    for n, data in new.items():
        print(f"#{n} {len(data['items'])} comments, last full read {data['full']}")


if __name__ == "__main__":
    main()
