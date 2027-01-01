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
For unwritten entries, compare the complete reading headers on both branches as well as in pull requests.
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

HEADER_LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)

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


def run(*command, data=None):
    try:
        # Also refuse lazy fetches on Git versions predating GIT_NO_LAZY_FETCH.
        env = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1", "GIT_ALLOW_PROTOCOL": ""}
        return subprocess.run(command, capture_output=True, input=data, text=data is None, cwd=ROOT,
                              env=env)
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
        if not isinstance(got, list):
            return out, "expected a list"
        if n > 1 and got and got == out[-len(got):]:
            return out, "the same page was returned twice"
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


def local_blobs(ids):
    """One read of all available headers by immutable blob ID, even in a partial checkout."""
    ids = list(dict.fromkeys(ids))
    if not ids:
        return {}
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in ids):
        raise Unknown("invalid blob ID")
    try:
        here = run("git", "cat-file", "--batch", data="".join(sha + "\n" for sha in ids).encode())
    except Unknown:
        return {}
    out, data = {}, here.stdout
    start = 0
    for sha in ids:
        end = data.find(b"\n", start)
        if end == -1:
            break
        meta = data[start:end].split()
        start = end + 1
        if meta == [sha.encode(), b"missing"]:
            continue
        if len(meta) != 3 or meta[:2] != [sha.encode(), b"blob"] or not meta[2].isdigit():
            break
        end = start + int(meta[2])
        if data[end:end + 1] != b"\n":
            break
        out[sha] = data[start:end]
        start = end + 1
    return out


def remote_blob(sha):
    """GitHub can answer for a blob absent from the local object store."""
    data = api(f"git/blobs/{sha}")
    try:
        raw = base64.b64decode("".join(data["content"].split()), validate=True)
        if (data.get("truncated") or data.get("sha", sha) != sha
                or hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() != sha):
            raise Unknown(f"incomplete or mismatched blob {sha[:12]}")
        return raw.decode("utf-8")
    except (KeyError, AttributeError, ValueError) as error:
        raise Unknown(f"cannot read blob {sha[:12]}") from error


def head(text):
    """A partial patch can show the title and still omit the commission. Require the closing line."""
    empty = {"title": "", "entry": None, "inquiry": None}
    if text.startswith("@@ -0,0 "):
        text = "\n".join(line[1:] for line in text.splitlines()[1:] if line.startswith("+"))
    match = re.match(r"\A---\r?\n(.*?)^---[ \t]*\r?$", text, re.S | re.M)
    if not match:
        return empty
    try:
        fields = yaml.load(match[1], Loader=HEADER_LOADER)
    except yaml.YAMLError:
        return empty
    if not isinstance(fields, dict) or not isinstance(fields.get("title"), str):
        return empty
    named = NAMED.search(" ".join(str(fields.get("commission", "")).split()))
    return {"title": fields["title"].strip(),
            "entry": named.group(1) if named else None, "inquiry": named.group(2) if named else None}


def full_history():
    try:
        return run("git", "rev-parse", "--is-shallow-repository").stdout.strip() == "false"
    except Unknown:
        return False


def local_files(base, head):
    """Use only the exact commits in GitHub's listing. Incomplete history falls back to the API."""
    if not all(re.fullmatch("[0-9a-f]{40}", rev) for rev in (base, head)):
        return None
    try:
        common = run("git", "merge-base", "--all", base, head)
        if common.returncode or len(common.stdout.split()) != 1:
            return None
        # A rename or copy is an addition at its destination. Ignore the deleted path.
        diff = run("git", "diff-tree", "-r", "--raw", "--no-renames", "--no-ext-diff", "--no-textconv",
                   "--no-abbrev", "--diff-filter=AMT", "-z", common.stdout.strip(), head, "--", READINGS)
    except (Unknown, UnicodeError):
        return None
    if diff.returncode or diff.stderr:
        return None
    fields = diff.stdout.split("\0")
    if fields.pop() or len(fields) % 2:
        return None
    out = []
    for meta, path in zip(fields[::2], fields[1::2]):
        _, _, _, sha, status = meta.split()
        out.append(dict(filename=path, sha=sha, status="added" if status == "A" else "modified"))
    return out


def added(pull, local):
    """The readings that a pull request brings, and what could not be read of it."""
    number, base, sha = pull["number"], pull["base"]["ref"], pull["head"]["sha"]
    files = local_files(pull["base"]["sha"], sha) if local else None
    why = None
    if files is None:
        files, why = pages(f"pulls/{number}/files")
        if why:
            return readings(pull, files), [f"#{number}: {why}"]
        try:
            now = api(f"pulls/{number}")
            count = len({f["filename"] for f in files})
            if (now["head"]["sha"], now["base"]["ref"], now["base"]["sha"]) != (sha, base, pull["base"]["sha"]):
                why = "the head or base changed while reading files"
            elif now["changed_files"] != count or count != len(files):
                why = f"{count} of its {now['changed_files']} files are listed"
        except Unknown as error:
            why = str(error)
    return readings(pull, files), [f"#{number}: {why}"] if why else []


def readings(pull, files):
    number, base, sha = pull["number"], pull["base"]["ref"], pull["head"]["sha"]
    out = []
    for f in files:
        page = PAGE.fullmatch(f["filename"])
        # Into another branch than the two we read, a change is all we see of a page that stands there.
        if page and (f["status"] in ("added", "renamed", "copied") or base not in BRANCHES and f["status"] != "removed"):
            whole = f["status"] == "added" and (f.get("patch") or "").startswith("@@ -0,0 ")
            out.append({"id": page.group(1), "blob": f["sha"], **head(f["patch"] if whole else ""), "place":
                        f"#{number}{' (draft)' if pull['draft'] else ''} into {base} at {pull['base']['sha'][:12]}, {f['status']}, at {sha[:12]}"})
    return out


class Scan:
    """What main, the working branch and all open pull requests hold, each at one revision that is printed."""

    def __init__(self):
        self.branches, self.trees, self.pulls, self.read = {}, {}, {}, {}
        self.texts, self.gaps = [], []
        self.headers, self.designs = {}, None
        local = full_history()
        for turn in range(ROUNDS):
            before = {**self.branches}, set(self.pulls)
            listed, listing = pages("pulls?state=open&sort=created&direction=asc")
            self.pulls = {(p["number"], p["head"]["sha"], p["base"]["ref"], p["base"]["sha"], p["draft"]): p
                          for p in listed}
            if len({p["number"] for p in listed}) != len(listed):
                listing = "a pull request appeared twice while paging"
            unread = [key for key in self.pulls if key not in self.read]
            with ThreadPoolExecutor(8) as pool:
                self.read.update(zip(unread, pool.map(lambda key: added(self.pulls[key], local), unread)))
            # After the pull requests: one that is merged meanwhile is then on its branch.
            missing = [why for name in BRANCHES if (why := self.look(name))]
            if turn and not listing and not missing and before == (self.branches, set(self.pulls)):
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
        if all(t["title"] for t in texts):
            return
        missing = sorted({t["blob"] for t in texts if not t["title"] and t["blob"] not in self.headers})
        local = local_blobs(missing)

        def fill(sha):
            try:
                header = head(local[sha].decode() if sha in local else remote_blob(sha))
                return header, None if header["title"] else "no complete header with a title"
            except (Unknown, ValueError) as error:
                return {}, str(error)

        with ThreadPoolExecutor(8) as pool:
            self.headers.update(zip(missing, pool.map(fill, missing)))
        for text in texts:
            if text["title"]:
                continue
            header, why = self.headers[text["blob"]]
            text.update(header)
            if why:
                gap = f"{text['id']} in {text['place']} could not be compared: {why}"
                if gap not in self.gaps:
                    self.gaps.append(gap)


def design(name, scan):
    """(the design on the working branch at this commit, where it was read), or the one in this checkout if it is new here."""
    commit = scan.branches.get(BASE)
    if not commit:
        raise Unknown(f"{BASE} could not be read")
    if scan.designs is None:
        scan.designs = folder(commit, DESIGNS)
    sha = scan.designs.get(f"{name}.yaml")
    here = ROOT / DESIGNS / f"{name}.yaml"
    if sha:
        local = local_blobs([sha])
        return yaml.safe_load(local[sha] if sha in local else remote_blob(sha)), f"design {sha[:12]} on {BASE} at {commit[:12]}"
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
    wanted = plain(question)
    similar = difflib.SequenceMatcher(None, "", wanted)
    for text in begun:
        title = plain(text["title"])
        if (text["entry"], text["inquiry"]) == (entry["id"], inquiry) or title == wanted:
            out.append(("begun", text))
        else:
            similar.set_seq1(title)
            # Both quick ratios are upper bounds. The threshold for a warning is unchanged.
            if atom(text["id"]) in entry.get("atoms", []) or (
                    similar.real_quick_ratio() > 0.8 and similar.quick_ratio() > 0.8 and similar.ratio() > 0.8):
                out.append(("near", text))
    return sorted(out, key=lambda pair: pair[0])


def show_id(name, scan):
    """Whether an ID is taken; the places with the same file together."""
    texts = [t for t in scan.merged + scan.texts if t["id"] == name]
    files = {}
    for text in texts:
        files.setdefault(text["blob"], []).append(text)
    said = "unknown" if scan.gaps else "nothing found"
    if files:
        said = "taken" if len(files) == 1 else f"taken, with {len(files)} different contents"
    print(f"\n{name}: {said}\n  {READINGS}/{name}.md")
    for sha, some in files.items():
        title = next((t["title"] for t in some if t["title"]), "")
        print(f"  {'the same file' if len(some) > 1 else 'file'} {sha[:12]}  {title}".rstrip())
        for text in some:
            print(f"    {text['place']}")
    return bool(files)


def show_design(name, scan):
    try:
        plan, where = design(name, scan)
    except (Unknown, yaml.YAMLError) as why:
        print(f"\n{name}: unknown")
        scan.gaps.append(f"{name}: {why}")
        return False
    print(f"\n{name}  ({where})")
    # Even the atom in the filename may differ when two writers chose different IDs.
    merged = scan.merged if any(not entry.get("exists") for entry in plan["readings"]) else []
    scan.heads(scan.texts + merged)
    found = False
    for entry in plan["readings"]:
        done = entry.get("exists")
        hits = compare(entry, name, entry["question"], scan.texts + ([] if done else merged))
        word = "written" if done else hits[0][0] if hits else "unknown" if scan.gaps else "nothing found"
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
    if scan.gaps:
        print("Incomplete scan. Any hits still count. Check the gaps before drafting anything else.")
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
