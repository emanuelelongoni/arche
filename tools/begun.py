#!/usr/bin/env python3
"""Has somebody already begun these readings? Run it before you write from a design.

    python3 tools/begun.py implicit averages      every reading of these inquiries: written, begun, near, or nothing found
    python3 tools/begun.py --id dev.a.b.c         is this reading ID taken, on main, on the working branch or in a pull request?
    python3 tools/begun.py --all                  every open pull request that adds readings, and which

A design whose reading has no `exists` may still be written in an open pull request: on 29 December 2026
eighteen readings were written twice for this reason. So this looks at the files that open pull requests, drafts
too, add or rename, and compares four things with the design: the inquiry and entry named under `commission`, the
question, and the atom named in the ID. The first two are certain. "near" means the same atom or nearly
the same question: open that text and compare what it answers before you write. An ID that is taken stays
taken, whatever its text says. The tool never decides which of two texts to keep.

Exit code 1: something asked for is written, begun or taken. 0: everything was read and nothing of the kind was
found. 2: nothing was found, but not everything could be read. What was found is printed in every case.

It needs `gh`, reads GitHub as it stands now and not this checkout's branches, and changes nothing in either.
It cannot see work that is not pushed, a pushed branch without a pull request, or somebody who starts at the
same moment. So let one named writer have each entry, and open a draft pull request with your first page.
Merged readings are compared by the `exists` of the design and by their atom, not by their question.
"""
import argparse
import base64
import difflib
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time
import traceback
from concurrent.futures import ThreadPoolExecutor

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
DESIGNS = "docs/proposals/levels/designs"
READINGS = "library/developments"
BASE = "claude/inquiry-uniform-fibres"
BRANCHES = ("main", BASE)
REPO = "repos/emanuelelongoni/arche"
PAGE = re.compile(r"library/developments/(dev\.[^/]+)\.md")
NAMED = re.compile(r'reading "([^"]+)" of the inquiry "([^"]+)"')
PAUSES = (1, 4)  # seconds before a read is tried again
ROUNDS = 4  # how often to look again while pull requests or branches still change
calls = []


class Unknown(Exception):
    """Something could not be read. The rest is still worth printing."""


def run(*command):
    try:
        return subprocess.run(command, capture_output=True, text=True, cwd=ROOT, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
    except FileNotFoundError:
        raise Unknown(f"{command[0]} is not installed") from None


def api(path):
    for pause in (*PAUSES, None):
        calls.append(path)
        done = run("gh", "api", f"{REPO}/{path}")
        try:
            if not done.returncode:
                return json.loads(done.stdout)
            why = done.stderr.strip()[:200]
        except ValueError:
            why = "the answer was cut off"
        if pause is None or re.search(r"HTTP 4(?!29)", why):
            raise Unknown(f"GitHub did not answer {path.split('?')[0]}: {why}")
        time.sleep(pause)


def pages(path):
    """All entries of a list, a hundred at a time, and why there may be more."""
    out, n = [], 1
    while True:
        try:
            got = api(f"{path}{'&' if '?' in path else '?'}per_page=100&page={n}")
        except Unknown as why:
            return out, str(why)
        out += got
        if len(got) < 100:
            return out, None
        n += 1


def folder(commit, path):
    """{name: blob or tree} of a folder at this commit, empty if there is none."""
    sha = commit
    for part in (*path.split("/"), None):
        got = api(f"git/trees/{sha}")
        if got.get("truncated"):
            raise Unknown(f"GitHub cut off the list of files in {path} at {commit[:9]}")
        names = {e["path"]: e["sha"] for e in got["tree"]}
        if part is None:
            return names
        if part not in names:
            return {}
        sha = names[part]


def blob(sha):
    """The file with exactly this content, from this checkout if it is here, else from GitHub."""
    try:
        here = run("git", "cat-file", "blob", sha)
    except Unknown:
        here = None
    return here.stdout if here and not here.returncode else base64.b64decode(api(f"git/blobs/{sha}")["content"]).decode("utf-8")


def head(text):
    """Title, entry and inquiry from the first lines of a page, or of the patch that adds it."""
    lines = [line.removeprefix("+") for line in text.splitlines() if not line.startswith("@@")][:16]
    top = "\n".join(lines)
    title = re.search(r"^title: *(.+)$", top, re.M)
    named = NAMED.search(top)
    return {"title": title.group(1).strip("'\" ") if title else "",
            "entry": named.group(1) if named else None, "inquiry": named.group(2) if named else None}


def added(pull):
    """The readings that a pull request brings, and what could not be read of it."""
    number, base, sha = pull["number"], pull["base"]["ref"], pull["head"]["sha"]
    files, why = pages(f"pulls/{number}/files")
    if not why and len(files) >= 100:  # GitHub lists 3,000 files at most, and says nothing about the rest
        try:
            now = api(f"pulls/{number}")
            if now["changed_files"] != len(files) or now["head"]["sha"] != sha:
                why = f"{len(files)} of its {now['changed_files']} files are listed"
        except Unknown as error:
            why = str(error)
    out = []
    for f in files:
        page = PAGE.fullmatch(f["filename"])
        # Into another branch than the two we read, a change is all we see of a page that stands there.
        if page and (f["status"] in ("added", "renamed", "copied") or base not in BRANCHES and f["status"] != "removed"):
            whole = f["status"] == "added" and (f.get("patch") or "").startswith("@@ -0,0 ")
            out.append({"id": page.group(1), "blob": f["sha"], **head(f["patch"] if whole else ""), "place":
                        f"#{number}{' (draft)' if pull['draft'] else ''} into {base} at {pull['base']['sha'][:12]}, {f['status']}, at {sha[:12]}"})
    return out, [f"#{number}: {why}"] if why else []


class Scan:
    """What main, the working branch and all open pull requests hold, each at one revision that is printed."""

    def __init__(self):
        self.branches, self.trees, self.pulls, self.read = {}, {}, {}, {}
        self.texts, self.gaps = [], []
        for turn in range(ROUNDS):
            before = {**self.branches}, set(self.pulls)
            listed, listing = pages("pulls?state=open&sort=created&direction=asc")
            self.pulls = {(p["number"], p["head"]["sha"], p["base"]["ref"]): p for p in listed}
            unread = [key for key in self.pulls if key not in self.read]
            with ThreadPoolExecutor(8) as pool:
                self.read.update(zip(unread, pool.map(added, [self.pulls[key] for key in unread])))
            # After the pull requests: one that is merged meanwhile is then on its branch.
            missing = [why for name in BRANCHES if (why := self.look(name))]
            if turn and before == (self.branches, set(self.pulls)):
                break
        else:
            missing.append(f"pull requests or branches changed during each of {ROUNDS} looks")
        self.gaps += missing + ([f"the list of open pull requests: {listing}"] if listing else [])
        # Of a listing that broke off, keep what an earlier one showed.
        for key, (texts, gaps) in self.read.items():
            if listing or key in self.pulls:
                self.texts += texts
                self.gaps += gaps
        self.merged = [{"id": page.group(1), "blob": sha, **head(""), "place": f"{name} at {self.branches[name][:12]}"}
                       for name, tree in self.trees.items() for path, sha in tree.items()
                       if (page := PAGE.fullmatch(f"{READINGS}/{path}"))]

    def look(self, name):
        try:
            sha = api(f"git/ref/heads/{name}")["object"]["sha"]
            if self.branches.get(name) != sha:
                self.trees[name] = folder(sha, READINGS)
                self.branches[name] = sha
        except Unknown as why:
            return f"branch {name}: {why}"

    def heads(self, texts):
        """Read the title and the commission where the patch did not show them."""
        def fill(text):
            if text["title"]:
                return
            try:
                text.update(head(blob(text["blob"])))
                why = None if text["title"] else "it has no title"
            except (Unknown, ValueError) as error:
                why = error
            if why:
                gap = f"{text['id']} in {text['place']} could not be compared: {why}"
                if gap not in self.gaps:
                    self.gaps.append(gap)
        with ThreadPoolExecutor(8) as pool:
            list(pool.map(fill, texts))


def design(name, commit):
    """(the design on the working branch at this commit, where it was read), or the one in this checkout if it is new here."""
    sha = folder(commit, DESIGNS).get(f"{name}.yaml") if commit else None
    here = ROOT / DESIGNS / f"{name}.yaml"
    if sha:
        return yaml.safe_load(blob(sha)), f"design {sha[:12]} on {BASE} at {commit[:12]}"
    if not commit:
        raise Unknown(f"{BASE} could not be read")
    if not here.exists():
        raise Unknown("there is no design of this name")
    text = here.read_bytes()
    sha = hashlib.sha1(b"blob %d\0" % len(text) + text).hexdigest()
    return yaml.safe_load(text), f"design {sha[:12]}, in this checkout only"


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


def show_id(name, scan):
    """Whether an ID is taken; the places with the same file together."""
    texts = [t for t in scan.merged + scan.texts if t["id"] == name]
    files = {}
    for text in texts:
        files.setdefault(text["blob"], []).append(text)
    said = "nothing found" if not files else "taken" if len(files) == 1 else f"taken, with {len(files)} different contents"
    print(f"\n{name}: {said}\n  {READINGS}/{name}.md")
    for sha, some in files.items():
        title = next((t["title"] for t in some if t["title"]), "")
        print(f"  {'the same file' if len(some) > 1 else 'file'} {sha[:12]}  {title}".rstrip())
        for text in some:
            print(f"    {text['place']}")
    return bool(files)


def show_design(name, scan):
    try:
        plan, where = design(name, scan.branches.get(BASE))
    except (Unknown, yaml.YAMLError) as why:
        print(f"\n{name}: unknown")
        scan.gaps.append(f"{name}: {why}")
        return False
    print(f"\n{name}  ({where})")
    # A merged reading that the design forgot shares an atom with its entry, so read those few.
    atoms = {a for entry in plan["readings"] if not entry.get("exists") for a in entry.get("atoms", [])}
    merged = [t for t in scan.merged if atom(t["id"]) in atoms]
    scan.heads(scan.texts + merged)
    found = False
    for entry in plan["readings"]:
        done = entry.get("exists")
        hits = compare(entry, name, entry["question"], scan.texts + ([] if done else merged))
        word = "written" if done else hits[0][0] if hits else "nothing found"
        found |= word in ("written", "begun")
        print(f"  {word:13} {entry['id']}: {entry['question']}")
        if done:
            places = [t["place"] for t in scan.merged if t["id"] == done]
            print(f"                  {done}  {'; '.join(places) or 'named by the design, but on neither branch'}")
        same = {}
        for kind, text in hits:
            same.setdefault((kind, text["id"], text["blob"]), []).append(text)
        for (kind, reading, sha), texts in same.items():
            print(f"                  {kind}: {reading}  {texts[0]['title'] or '(its text could not be read)'}")
            for text in texts:
                print(f"                    {text['place']}, file {sha[:12]}")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("inquiry", nargs="*", help="the name of a design, without .yaml")
    parser.add_argument("--id", nargs="+", default=[], metavar="DEV", help="IDs of readings, such as dev.a.b.c")
    parser.add_argument("--all", action="store_true", help="list what every open pull request adds")
    args = parser.parse_args()
    if not args.inquiry and not args.all and not args.id:
        parser.error("name an inquiry, or say --id or --all")
    if wrong := [name for name in args.id if not re.fullmatch(r"dev\.[\w.-]+", name) or name.endswith(".md")]:
        parser.error(f"not the ID of a reading: {', '.join(wrong)}")
    began = time.monotonic()
    calls.clear()
    scan = Scan()
    print("; ".join(f"{name} at {scan.branches.get(name, 'unknown')}" for name in BRANCHES)
          + f"; {len(scan.pulls)} open pull requests")
    if args.all:
        scan.heads(scan.texts)
        for text in scan.texts:
            print(f"{text['inquiry'] or '-':22} {text['id']}  {text['title']}\n    {text['place']}, file {text['blob'][:12]}")
    found = [show_id(name, scan) for name in args.id] + [show_design(name, scan) for name in args.inquiry]
    print()
    for gap in scan.gaps:
        print(f"Not read: {gap}")
    print(f"{len(calls)} requests to GitHub, {time.monotonic() - began:.0f} seconds.")
    if any(found):
        print("Something asked for is written, begun or taken: do not draft it again before you have looked there.")
        return 1
    if scan.gaps:
        print("Unknown: not everything could be read, so this is no answer. Ask again.")
        return 2
    if found:
        print("Nothing found reserves nothing: agree on one writer for each entry, and open a draft pull request with the first page.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:  # Python would exit with 1, which here means that something was found
        traceback.print_exc()
        print("Unknown: the check itself failed, so this is no answer.", file=sys.stderr)
        sys.exit(2)
