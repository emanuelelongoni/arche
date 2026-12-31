#!/usr/bin/env python3
"""Reads the editors' comments of the live site and answers them. Which comment is whose work: docs/agents/editorial.md.

    python3 tools/editorial.py list                  # the comments that wait for work, as text
    python3 tools/editorial.py list --json           # every open comment with all fields
    python3 tools/editorial.py take <id> ...         # says on the page that Claude has them
    python3 tools/editorial.py reply <id> --file f   # answers with a question; the comment stays open
    python3 tools/editorial.py reply <id> --file f --settle

`list` writes what it read to a file outside the repository, and `take` and `reply` name the comment as it stood there. If the
editor has changed it since, nothing happens and the exit code is 1: list again and read the new words.

The key (web/SETUP.md, "Claude, who works on the comments") is a network secret of the cloud environment, which the network
puts in place of the stand-in sent here. The environment variable EDITORIAL_KEY is used if there is one. Never print the key.
Comments are private and this repository is public: no words of a comment in a file here, a commit or a pull request.
"""
import argparse
import json
import os
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path

SITE = "https://www.arche.academy"
STATES = {"new": "NEW", "reopened": "OPENED AGAIN", "taken": "TAKEN, NOT ANSWERED", "asked": "WAITS FOR THE EDITOR"}


def seen_file():
    return Path(os.environ.get("EDITORIAL_SEEN") or Path(tempfile.gettempdir()) / "arche-editorial.json")


def state(comment):
    """A comment is handed over when it is taken, and loses that when its editor changes it or opens it again."""
    if comment["handed"]:
        return "asked" if comment["reply"] else "taken"
    return "reopened" if comment["reply"] else "new"


def call(body=None):
    site = os.environ.get("EDITORIAL_SITE", SITE)
    key = os.environ.get("EDITORIAL_KEY") or "put-in-by-the-network"
    request = urllib.request.Request(site + "/api/editorial/work", data=None if body is None else json.dumps(body).encode(),
                                     headers={"authorization": f"Bearer {key}", "content-type": "application/json", "user-agent": "arche-editorial"})
    try:
        with urllib.request.urlopen(request, timeout=60) as answer:
            return json.load(answer)
    except urllib.error.HTTPError as error:
        try:
            why = json.loads(error.read()).get("why")
        except (ValueError, AttributeError):
            why = None
        if error.code == 403 and why == "closed":
            sys.exit("The site refused the key. Is EDITORIAL_KEY set in Vercel, was the site deployed since, and is the same key a network secret here?")
        if error.code == 404:
            sys.exit("The site that is live does not have this address yet.")
        sys.exit(f"The site answered {error.code} ({why or 'and not in its own words, so perhaps the protection against bots'}).")
    except urllib.error.URLError as error:
        sys.exit(f"The site could not be reached: {error.reason}")


def as_text(comments):
    """The comments page by page, with what is needed to find each passage in the source."""
    lines = []
    for page in dict.fromkeys(c["page"] for c in comments):
        some = [c for c in comments if c["page"] == page]
        lines.append(f"{some[0]['title']} ({page})")
        for c in some:
            spot = c["spot"] or {}
            lines.append(f"  {c['id']}  {STATES[state(c)]}  written {c['at'][:16]} on version {(c['version'] or 'unknown')[:12]}")
            for name, label in (("kind", "on"), ("within", "in the entry"), ("heading", "under"), ("quote", "words")):
                if spot.get(name):
                    lines.append(f"    {label}: {' '.join(spot[name].split())}")
            lines += [f"    > {line}" for line in c["words"].splitlines()]
            if c["reply"]:
                lines += ["    answered before:"] + [f"    < {line}" for line in c["reply"].splitlines()]
    return "\n".join(lines)


def answers(ids, seen, reply=None, settles=False):
    """What is sent for some comments, each as it stood when it was read."""
    known = {c["id"]: c for c in seen}
    if unknown := [i for i in ids if i not in known]:
        sys.exit(f"Not in the last list: {', '.join(unknown)}. Run `list` first.")
    return [{"id": i, "changed": known[i]["changed"], "reply": reply, "settles": settles} for i in ids]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    show = commands.add_parser("list")
    show.add_argument("--json", action="store_true", help="every open comment, also those that wait for the editor")
    commands.add_parser("take").add_argument("ids", nargs="+")
    reply = commands.add_parser("reply")
    reply.add_argument("id")
    reply.add_argument("--file", required=True, help="the answer, or - for what comes in")
    reply.add_argument("--settle", action="store_true", help="the comment is dealt with")
    args = parser.parse_args(argv)
    if args.command == "list":
        comments = call()["comments"]
        file = seen_file()
        file.touch(mode=0o600)
        file.write_text(json.dumps(comments), encoding="utf-8")
        work = [c for c in comments if state(c) != "asked"]
        print(json.dumps(comments, ensure_ascii=False, indent=1) if args.json else as_text(work) or "Nothing waits for work.")
        return 0
    try:
        seen = json.loads(seen_file().read_text(encoding="utf-8"))
    except FileNotFoundError:
        sys.exit("Run `list` first.")
    if args.command == "take":
        ids, sent = args.ids, answers(args.ids, seen)
    else:
        words = sys.stdin.read() if args.file == "-" else Path(args.file).read_text(encoding="utf-8")
        if not words.strip():
            sys.exit("The answer is empty.")
        ids, sent = [args.id], answers([args.id], seen, words.strip(), args.settle)
    done = call(sent)["done"]
    for i in ids:
        print(f"{i}  {'done' if i in done else 'NOT DONE: its editor has changed, settled or deleted it since. List again.'}")
    return 0 if set(ids) == set(done) else 1


if __name__ == "__main__":
    sys.exit(main())
