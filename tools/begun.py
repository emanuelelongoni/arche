#!/usr/bin/env python3
"""Has somebody already begun these readings? Run it before you write from a design.

    python3 tools/begun.py implicit averages      every reading of these inquiries: written, begun, or free
    python3 tools/begun.py --all                  every open pull request that adds readings, and which

A design whose reading has no `exists` may still be written in an open pull request: on 29 December 2026
eighteen readings were written twice for this reason. So this looks at the files that open pull requests
add, and compares four things with the design: the inquiry and entry named under `commission`, the
question, and the atom named in the ID. The first two are certain. "near" means the same atom or nearly
the same question: open that text and compare what it answers before you write.

It needs `gh`. It cannot see work that is not pushed, so open a draft pull request with your first page.
The designs are read as they stand on the integration branch now, not in your checkout, which may be behind.
Exit code 1 if something asked for has been begun, 2 if that could not be found out.
"""
import argparse
import difflib
import json
import os
import pathlib
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
DESIGNS = "docs/proposals/levels/designs"
BASE = "claude/inquiry-uniform-fibres"
REPO = "repos/emanuelelongoni/arche"
PAGE = re.compile(r"library/developments/(dev\.[^/]+)\.md")
NAMED = re.compile(r'reading "([^"]+)" of the inquiry "([^"]+)"')


def unknown(why):
    print(f"Nothing is known: {why}", file=sys.stderr)
    # Threads may be running, so an ordinary exit would wait for the others.
    os._exit(2)


def run(*command):
    try:
        return subprocess.run(command, capture_output=True, text=True, cwd=ROOT)
    except FileNotFoundError:
        unknown(f"{command[0]} is not installed.")


def api(path):
    done = run("gh", "api", f"{REPO}/{path}")
    if done.returncode:
        unknown(f"GitHub did not answer. {done.stderr.strip()}")
    return json.loads(done.stdout)


def design(name):
    """The design on the integration branch, or the one in this checkout if it is new here. None if there is neither."""
    there = run("git", "show", f"origin/{BASE}:{DESIGNS}/{name}.yaml")
    here = ROOT / DESIGNS / f"{name}.yaml"
    text = there.stdout if not there.returncode else here.read_text(encoding="utf-8") if here.exists() else None
    return text and yaml.safe_load(text)


def pages(path):
    """All entries of a list, a hundred at a time."""
    out, n = [], 1
    while True:
        got = api(f"{path}{'&' if '?' in path else '?'}per_page=100&page={n}")
        out += got
        if len(got) < 100:
            return out
        n += 1


def head(text):
    """Title, entry and inquiry from the first lines of a page, or of the patch that adds it."""
    lines = [line.removeprefix("+") for line in text.splitlines() if not line.startswith("@@")][:16]
    top = "\n".join(lines)
    title = re.search(r"^title: *(.+)$", top, re.M)
    named = NAMED.search(top)
    return {"title": title.group(1).strip("'\" ") if title else "",
            "entry": named.group(1) if named else None, "inquiry": named.group(2) if named else None}


def added(pull):
    out = []
    for f in pages(f"pulls/{pull['number']}/files"):
        page = PAGE.fullmatch(f["filename"])
        if page and f["status"] == "added":
            if "patch" not in f:
                print(f"#{pull['number']}: GitHub does not show {page.group(1)}, so look at it yourself.", file=sys.stderr)
            out.append({"id": page.group(1), "pull": pull["number"], **head(f.get("patch", ""))})
    return out


def atom(reading):
    return ".".join(reading.split(".")[1:-1])


def plain(question):
    return re.sub(r"\W+", " ", question).lower().strip()


def compare(entry, inquiry, question, begun):
    """The texts begun for this entry of a design: (certain or near, text), certain ones first."""
    out = []
    for text in begun:
        if (text["entry"], text["inquiry"]) == (entry["id"], inquiry) or plain(text["title"]) == plain(question):
            out.append(("begun", text))
        elif atom(text["id"]) in entry.get("atoms", []) or \
                difflib.SequenceMatcher(None, plain(text["title"]), plain(question)).ratio() > 0.8:
            out.append(("near", text))
    return sorted(out, key=lambda pair: pair[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("inquiry", nargs="*", help="the name of a design, without .yaml")
    parser.add_argument("--all", action="store_true", help="list what every open pull request adds")
    args = parser.parse_args()
    if not args.inquiry and not args.all:
        parser.error("name an inquiry, or say --all")
    fetched = run("git", "fetch", "-q", "origin", f"+refs/heads/{BASE}:refs/remotes/origin/{BASE}")
    if fetched.returncode:
        unknown(f"the integration branch could not be fetched. {fetched.stderr.strip()}")
    designs = {name: design(name) for name in args.inquiry}
    if missing := [name for name, found in designs.items() if not found]:
        parser.error(f"no design of this name: {', '.join(missing)}")
    with ThreadPoolExecutor(8) as pool:
        begun = [text for texts in pool.map(added, pages("pulls?state=open")) for text in texts]
    if args.all:
        for text in sorted(begun, key=lambda t: (-t["pull"], t["id"])):
            print(f"#{text['pull']}  {text['inquiry'] or '-':22} {text['id']}  {text['title']}")
    found = False
    for name, plan in designs.items():
        print(f"\n{name}")
        for entry in plan["readings"]:
            hits = compare(entry, name, entry["question"], begun)
            word = "written" if entry.get("exists") else hits[0][0] if hits else "free"
            found |= word == "begun"
            print(f"  {word:8} {entry['id']}: {entry['question']}")
            for kind, text in hits:
                print(f"             {kind} in #{text['pull']}: {text['id']}  {text['title']}")
    return found


if __name__ == "__main__":
    sys.exit(main())
