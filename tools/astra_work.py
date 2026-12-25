#!/usr/bin/env python3
"""Batches for GPT-6.3 Astra in Codex: Lean certificates and reviews, in sessions that work side by side.

    python3 tools/astra_work.py next [certify|review]          take the next piece of work, and say what it is
    python3 tools/astra_work.py save NAME [-m MESSAGE]         push the certificates so far, and keep the claim
    python3 tools/astra_work.py finish NAME --report FILE      check the certificates, push them, hand in the report
    python3 tools/astra_work.py post NAME --report FILE        hand in a review
    python3 tools/astra_work.py board                          who has what, and what is still to do
    python3 tools/astra_work.py back NAME                      put a piece back: its result was not accepted, or it was dropped

Nothing keeps a list of the work by hand. To certify are the atoms without a `lean:` block, and the drills and claims of
pages with `status: open`; to review is the queue of tools/astra.py. The newest text counts: open pull requests that are
not drafts, then branch AHEAD, then main. docs/agents/astra-batch/plan.json holds the few pieces that no program can
find, and the pull requests to pass over.

A claim is a comment on issue BOARD. The earliest comment that names a piece holds it. A claim that was not renewed
for STALE hours (a session ended, or hit its usage limit) no longer counts, and the next session goes on from its branch.
What was tried in vain is not given out again. Nothing here merges anything.
"""
import argparse
import datetime
import json
import platform
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import astra  # noqa: E402

BOARD = 1686
STALE = 3  # hours
WEEK = 7 * 24  # hours: over this time certificates and reviews get an equal number of pieces
CERTIFY, REVIEW = 8, 6  # at most so many proofs, or atoms to review, in one piece
CLAIM = re.compile(r"<!-- astra-claim (\{.*\}) -->")
FOLDER = "lean/Arche/Lessons/Astra"
NOTES = "docs/agents/astra-batch"
PROVED = ["proof", "witness", "solution"]  # in this order, first where the statement has no certificate at all; an example of a new pull request comes last
SETTLE = 4  # seconds until every session sees a new comment


# ---- the board ----

def now():
    return datetime.datetime.now(datetime.timezone.utc)


def board():
    """All claims, oldest first."""
    out = []
    for c in astra.comments(BOARD):
        found = CLAIM.search(c["body"]) if c["author_association"] in astra.TRUSTED else None
        if found:
            out.append({**json.loads(found[1]), "comment": c["id"], "url": c["html_url"]})
    return out


def age(claim):
    return (now() - datetime.datetime.fromisoformat(claim["at"])).total_seconds() / 3600


def followed(claim, claims):
    return any(c.get("after") == claim["comment"] for c in claims)


def holds(claim, claims):
    """Whether this claim keeps others from its units."""
    if claim["state"] == "done":
        return claim["kind"] != "review"  # a review counts by its record, so a text that changes comes back
    return claim["state"] == "working" and age(claim) < STALE and not followed(claim, claims)


def written(claim, text):
    kept = {k: v for k, v in claim.items() if k not in ("comment", "url")}
    hidden = json.dumps(kept).replace("<", "\\u003c").replace(">", "\\u003e")
    return f"{astra.quiet(text).replace('<!--', '&lt;!--')}\n\n<!-- astra-claim {hidden} -->"


def update(claim, text=None):
    text = text or f"**{claim['name']}**: {astra.NAME} is at work on\n\n" + "\n".join(f"- `{u}`" for u in claim["units"])
    astra.gh(f"issues/comments/{claim['comment']}", {"body": written(claim, text)}, "PATCH")


def take(claim):
    """Post the claim. True if no earlier claim holds one of its units or its name."""
    text = f"**{claim['name']}**: {astra.NAME} is at work on\n\n" + "\n".join(f"- `{u}`" for u in claim["units"])
    posted = astra.gh(f"issues/{BOARD}/comments", {"body": written(claim, text)})
    claim.update(comment=posted["id"], url=posted["html_url"])
    time.sleep(SETTLE)
    claims = board()
    for other in claims:
        if other["comment"] < claim["comment"] and holds(other, claims) and (
                set(other["units"]) & set(claim["units"]) or other["name"] == claim["name"]):
            astra.gh(f"issues/comments/{claim['comment']}", method="DELETE")
            return False
    return True


# ---- what there is to do ----

def plan():
    """The plan on main, whatever this checkout holds."""
    return json.loads(astra.git("show", f"origin/main:{NOTES}/plan.json"))


def waiting(skip):
    """Open pull requests of this repository that are finished but not merged, oldest first."""
    pulls = astra.gh("pulls?state=open&sort=created&direction=asc&per_page=100")
    return [p for p in pulls if not p["draft"] and p["number"] not in skip
            and (p["head"]["repo"] or {}).get("full_name") == astra.REPO and not p["head"]["ref"].startswith("codex/")]


class Library:
    """The newest text: open pull requests, then the integration branch, then main."""

    def __init__(self, skip=()):
        self.main = astra.Tree("origin/main")
        ahead = astra.git("rev-parse", "--verify", "--quiet", astra.AHEAD, fails=True).strip()
        self.base = astra.Tree(ahead) if ahead else self.main
        self.pulls = []  # (number, branch, tree, changed units)
        for pull in waiting(skip):
            tree = astra.Tree(f"origin/{pull['head']['ref']}")
            self.pulls.append((pull["number"], pull["head"]["ref"], tree,
                               astra.changed_units(tree, f"origin/{pull['base']['ref']}")))


def field(name, text):
    found = re.search(rf"^{name}: *(\S+)", text, re.M)
    return found and found[1].strip("'\"")


def target_of(text):
    return field("proves", text) or field("refutes", text) or field("solves", text)


def open_files(tree):
    """Files of drills, pages and readings that hold a claim whose certificate is still open."""
    return [p for p in tree.files if p.endswith(".yaml") and (
        p.startswith(("library/drills/", "library/pages/")) or p.endswith("/mathematics.yaml"))
        and re.search(r"^ *status: open$", tree.read(p), re.M)]


def uncertified(library, busy):
    """(tier, tree, branch, unit, lesson, statement, weight) for each proof without a certificate that nobody has.

    A file of drills or claims with open certificates is one unit, and a piece of its own.
    """
    out, seen = [], set(busy)
    base_branch = astra.AHEAD.removeprefix("origin/") if library.base is not library.main else "main"
    places = [(i, tree, branch, [u[5:] for u in units if u.startswith("atom:")], PROVED + ["example"])
              for i, (_, branch, tree, units) in enumerate(library.pulls)]
    places.append((len(places), library.base, base_branch, sorted(library.base.atoms), PROVED))
    users = defaultdict(int)
    sure = set()  # statements that have a certificate, their own or that of a proof
    for name in library.base.atoms:
        text = library.base.read(library.base.atoms[name])
        if re.search(r"^lean:", text, re.M):
            sure |= {name, target_of(text) or name}
        for need in set(re.findall(r"^- atom: (\S+)", text, re.M)):
            if not name.startswith(need + "."):
                users[need] += 1
    for place, tree, branch, names, kinds in places:
        for path in open_files(tree):
            if f"file:{path}" not in seen:
                seen.add(f"file:{path}")
                out.append(((place, False, -1), tree, branch, f"file:{path}", ("Claims", path), path, 0))
        for name in names:
            text = tree.read(tree.atoms[name])
            kind = field("kind", text)
            if kind not in kinds or f"atom:{name}" in seen or re.search(r"^lean:", text, re.M):
                continue
            seen.add(f"atom:{name}")
            target = target_of(text) or name
            lesson = re.search(r"^source:\n  path: (\S+)", text, re.M)
            out.append(((place, target in sure, kinds.index(kind)), tree, branch, f"atom:{name}",
                        (field("cluster", text), Path(lesson[1]).stem.replace("README", "") if lesson else ""), target, users[target]))
    return out


def about(unit):
    """The ID that a unit is about, for a file that of its page, reading or drills."""
    name = unit.split(":", 1)[1]
    if unit.startswith("file:"):
        path = Path(name)
        name = path.parent.name if path.name == "mathematics.yaml" else path.name.removesuffix(".yaml").removesuffix(".mathematics")
    return name


def camel(text):
    return "".join(w[:1].upper() + w[1:] for w in re.split(r"[^A-Za-z0-9]+", text) if w and not w.isdigit())


def fresh_name(stem, claims, folders=()):
    taken = {c["name"] for c in claims if c["state"] != "back"} | set(folders)
    n = 1
    while f"{stem}{n}" in taken:
        n += 1
    return f"{stem}{n}"


def to_certify(library, claims):
    busy = {u for c in claims if holds(c, claims) for u in c["units"]}
    todo = uncertified(library, busy)
    if not todo:
        return None
    tier = min(t[0] for t in todo)
    todo = [t for t in todo if t[0] == tier]
    first = min(todo, key=lambda t: (-t[6], t[5], t[3]))
    some = sorted((t for t in todo if t[4] == first[4]), key=lambda t: (-t[6], t[5], t[3]))[:CERTIFY]
    folders = {p.split("/")[4] for p in library.base.files if p.startswith(f"{FOLDER}/") and p.count("/") > 4}
    stem = camel(" ".join(first[4])) if first[0][2] >= 0 else camel("claims " + about(first[3]))
    return {"name": fresh_name(stem, claims, folders), "kind": "certify",
            "units": [t[3] for t in some], "start": first[2]}


def to_review(library, claims, records):
    busy = {u for c in claims if holds(c, claims) for u in c["units"]}
    done = {(r["unit"], r["text"]) for r in records[0]}
    todo = []  # (unit, tree), the most important first
    for _, _, tree, units in library.pulls:
        units = sorted(units, key=lambda u: astra.ORDER.index(u.split(":")[0]))
        todo += [(u, tree) for u in units if (u, tree.fingerprint(u)) not in done]
    rest = astra.queue(*astra.present("origin/main", astra.AHEAD), *records)
    todo += [(u, t) for u, t, _ in rest if t.sha == library.base.sha] + [(u, t) for u, t, _ in rest if t.sha != library.base.sha]
    first = {}
    for u, t in todo:
        first.setdefault(u, t)
    todo = {u: t for u, t in first.items() if u not in busy}
    if not todo:
        return None
    unit, tree = next(iter(todo.items()))
    kind, name = unit.split(":", 1)
    some = [unit]
    if kind in ("reading", "page") and f"drills:{name}" in todo:
        some.append(f"drills:{name}")
    if kind == "atom":
        cluster = tree.atoms[name].split("/")[2]
        some = [u for u, t in todo.items() if u.startswith("atom:") and t.sha == tree.sha
                and t.atoms[u[5:]].split("/")[2] == cluster][:REVIEW]
        name = cluster
    return {"name": fresh_name(f"Read{camel(name)}", claims), "kind": "review", "units": some,
            "shas": {u: todo[u].sha for u in some}}


def by_hand(asked, claims):
    busy = {c["name"] for c in claims if holds(c, claims)}
    for a in asked:
        if a["name"] not in busy:
            return {"name": a["name"], "kind": "certify", "units": [f"asked:{a['name']}"], "start": a["start"],
                    "asked": a}
    return None


def choose(kind, claims, library, todo, records):
    """The next piece: what a session left behind, what was asked for by hand, then the kind that had fewer lately."""
    for c in claims:
        if c["state"] == "working" and c["kind"] == "certify" and kind != "review" \
                and not holds(c, claims) and not followed(c, claims):
            return {**{k: c[k] for k in ("name", "kind", "units", "start", "asked") if k in c}, "after": c["comment"]}
    asked = by_hand(todo["asked"], claims) if kind != "review" else None
    if asked:
        return asked
    lately = [c["kind"] for c in claims if c["state"] != "back" and age(c) < WEEK]
    order = [kind] if kind else sorted(["certify", "review"], key=lately.count)
    for k in order:
        found = to_certify(library, claims) if k == "certify" else to_review(library, claims, records)
        if found:
            return found
    return None


# ---- the worktree for certificates ----

def desk(name):
    return astra.ROOT / f"build/astra/{name}.json"


def work():
    return astra.ROOT / "build/work"


def branch_of(name):
    return "codex/cert-" + re.sub(r"(?<!^)(?=[A-Z])", "-", name).lower()


def run(*args, cwd=None):
    r = subprocess.run([str(a) for a in args], cwd=cwd or work(), capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"astra: {' '.join(map(str, args[:3]))}: {(r.stdout + r.stderr).strip()[-3000:]}")
    return r.stdout


def packages():
    """Give the worktree its own copy of Mathlib, from a checkout that has built the same version."""
    lean = work() / "lean"
    if (lean / ".lake/packages/mathlib/.lake/build").exists():
        return "ready"
    want = (lean / "lake-manifest.json").read_bytes()
    for line in run("git", "worktree", "list", "--porcelain").splitlines():
        other = Path(line.removeprefix("worktree ")) / "lean"
        if line.startswith("worktree ") and other != lean and (other / ".lake/packages/mathlib/.lake/build").exists() \
                and (other / "lake-manifest.json").read_bytes() == want:
            shutil.rmtree(lean / ".lake", ignore_errors=True)
            run("cp", "-cR" if platform.system() == "Darwin" else "-a", other / ".lake", lean / ".lake")
            return "copied from another checkout"
    return "MISSING: run `lake exe cache get` in build/work/lean (it can take twenty minutes)"


def prepare(claim):
    if not astra.git("rev-parse", "--verify", "--quiet", f"origin/{claim['start']}", fails=True):
        claim["start"] = astra.AHEAD.removeprefix("origin/")  # the pull request has been merged and its branch deleted
    if not work().exists():
        run("git", "worktree", "add", "--detach", work(), f"origin/{claim['start']}", cwd=astra.ROOT)
    if run("git", "status", "--porcelain").strip():
        sys.exit("astra: build/work holds changes that were not saved. Save them, or remove them, then ask again.")
    mine = f"origin/{branch_of(claim['name'])}"
    old = subprocess.run(["git", "rev-parse", "--verify", "--quiet", mine], cwd=work(), capture_output=True)
    begun = not old.returncode  # left behind, or put back
    run("git", "checkout", "-q", "--detach", mine if begun else f"origin/{claim['start']}")
    return packages(), begun


def held(name):
    """The claim that this session took, if nobody has taken it over since."""
    if not desk(name).exists():
        sys.exit(f"astra: this checkout has not taken {name}; ask for work with `next`")
    claim = json.loads(desk(name).read_text())
    claims = board()
    if followed(claim, claims) or not any(c["comment"] == claim["comment"] and c["state"] == "working" for c in claims):
        sys.exit(f"astra: {name} is no longer yours: another session went on with it, or it is finished. Take other work.")
    return claim


def save(claim, message):
    folder = f"{FOLDER}/{claim['name']}/"
    changed = [line[3:].strip('"') for line in run("git", "status", "--porcelain", "-uall").splitlines()]
    other = [p for p in changed if not p.startswith(folder)]
    if other:
        sys.exit(f"astra: only files in {folder} belong to this piece; undo {', '.join(other[:9])}")
    if changed:
        run("git", "add", folder)
        run("git", "commit", "-qm", f"{claim['name']}: {message} ({astra.NAME})")
    run("git", "push", "-q", "origin", f"HEAD:refs/heads/{branch_of(claim['name'])}")
    claim["at"] = now().isoformat(timespec="seconds")


# ---- the commands ----

def notes(claim, library):
    """Files with the writers' hints that name a unit of this piece or its pull request."""
    words = {about(u) for u in claim["units"]}
    words |= {str(n) for n, branch, tree, _ in library.pulls
              if branch == claim.get("start") or tree.sha in claim.get("shas", {}).values()}
    out = []
    for path in astra.git("ls-tree", "-r", "--name-only", "origin/main", "--", NOTES).splitlines():
        text = astra.git("show", f"origin/main:{path}") if path.endswith(".md") else ""
        if any(re.search(rf"(?<![\w.-]){re.escape(w)}(?![\w-]|\.\w)", text) for w in words):
            out.append(path)
    return out


def next_piece(kind):
    astra.git("fetch", "-q", "origin")
    if work().exists() and run("git", "status", "--porcelain").strip():
        sys.exit("astra: build/work holds changes that were not saved. Save them, or remove them, then ask again.")
    todo, records = plan(), astra.records()
    library = Library(todo["skip"])
    for _ in range(6):
        claim = choose(kind, board(), library, todo, records)
        if not claim:
            print("Nothing is left to take. Stop here.")
            return 0
        claim.update(state="working", at=now().isoformat(timespec="seconds"))
        if take(claim):
            break
    else:
        sys.exit("astra: other sessions were faster six times; ask again")
    desk(claim["name"]).parent.mkdir(parents=True, exist_ok=True)
    desk(claim["name"]).write_text(json.dumps(claim))
    print(f"{claim['name']}: {claim['kind']}\n")
    if claim["kind"] == "review":
        for unit in claim["units"]:
            tree = astra.Tree(claim["shas"][unit])
            print(f"{unit}\n  commit {tree.sha}\n  " + "\n  ".join(tree.parts(unit)))
            print("  rests on:\n    " + "\n    ".join(tree.context(unit)))
    else:
        mathlib, begun = prepare(claim)
        folder = f"{FOLDER}/{claim['name']}"
        print(f"worktree      build/work, at {'the work of an earlier session' if begun else claim['start']}\n"
              f"Mathlib       {mathlib}\n"
              f"write only in {folder}/\n"
              f"namespace     Arche.Lessons.Astra.{claim['name']}.<File>\n"
              f"list          {folder}/certificates.txt\n")
        if "asked" in claim:
            print(f"{claim['asked']['task']}\n")
        elif claim["units"][0].startswith("file:"):
            print(f"Certify every entry of {claim['units'][0][5:]} with `status: open`.\n"
                  "First field of each line of the list: <this file>#<id of the entry>.")
        else:
            print("\n".join(u[5:] for u in claim["units"]))
    for path in notes(claim, library):
        print(f"\nnotes of the writer: git show origin/main:{path}")
    return 0


def open_entries(text):
    """IDs of the entries whose own certificate is open; `id:` comes first in each entry."""
    out, last = [], None
    for line in text.splitlines():
        found = re.match(r" *- id: *(\S+)", line)
        last = found[1].strip("'\"") if found else last
        if re.fullmatch(r" *status: open", line) and last not in out:
            out.append(last)
    return out


def report(path, start):
    text = Path(path).read_text(encoding="utf-8").strip()
    if not text.startswith(start):
        sys.exit(f"astra: the report must begin with '{start}'")
    if len(text) > 55_000:
        sys.exit("astra: the report is too long for a comment on GitHub; keep it under 55,000 characters")
    return text


def finish(claim, path):
    text = report(path, f"## {astra.NAME} certificates")
    listed = work() / FOLDER / claim["name"] / "certificates.txt"
    rows = listed.read_text(encoding="utf-8").splitlines() if listed.exists() else []
    have = {line.split("|")[0].strip() for line in rows if line.strip()}
    asked = [u[5:] for u in claim["units"] if u.startswith("atom:")]
    for path in (u[5:] for u in claim["units"] if u.startswith("file:")):
        asked += [f"{path}#{i}" for i in open_entries((work() / path).read_text(encoding="utf-8"))]
    left = [a for a in asked if a not in have]
    silent = [a for a in left if a.split("#")[-1] not in text]
    if silent:
        sys.exit(f"astra: no certificate and no reason in the report for {', '.join(silent)}")
    if have:
        print(run(sys.executable, astra.ROOT / "tools/lean_accept.py", "--tree", work(), listed).strip())
        save(claim, f"{len(have)} certificates")
    claim.update(state="done", left=left)
    link = f"https://github.com/{astra.REPO}/compare/{claim['start']}...{branch_of(claim['name'])}"
    update(claim, f"{text}\n\n{len(have)} certificates, {len(left)} left. " + (f"[The files]({link})" if have else ""))
    print(f"handed in: {claim['url']}")


def post(claim, path):
    text = report(path, f"## {astra.NAME} review")
    marks = [astra.record(u, astra.Tree(claim["shas"][u]), by=astra.NAME, way="codex") for u in claim["units"]]
    link = astra.comment(astra.LEDGER, astra.quiet(text) + "\n", *marks)
    claim["state"] = "done"
    update(claim, f"**{claim['name']}**: read, {link}")
    print(f"handed in: {link}")


def show_board():
    astra.git("fetch", "-q", "origin")
    claims, records = board(), astra.records()
    library = Library(plan()["skip"])
    for c in claims:
        state = c["state"]
        if state == "working":
            state = "taken over" if followed(c, claims) else "working" if holds(c, claims) else "left behind"
        print(f"{state:12}{c['kind']:9}{c['name']:34}{len(c['units'])} units, {len(c.get('left', []))} left  {c['url']}")
    busy = {u for c in claims if holds(c, claims) for u in c["units"]}
    counts = defaultdict(int)
    for (place, _, kind), *_ in uncertified(library, busy):
        waits = place < len(library.pulls)
        counts["in pull requests" if waits else "files of claims" if kind < 0 else f"of kind {PROVED[kind]}"] += 1
    print("to certify: " + ", ".join(f"{n} {k}" for k, n in counts.items()))
    print(f"to review: {len(astra.queue(*astra.present('origin/main', astra.AHEAD), *records))} units, "
          f"and {sum(len(p[3]) for p in library.pulls)} that pull requests change")


def main(argv=None):
    top = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = top.add_subparsers(dest="command", required=True)
    sub.add_parser("next").add_argument("kind", nargs="?", choices=("certify", "review"))
    sub.add_parser("board")
    for name in ("save", "finish", "post", "back"):
        p = sub.add_parser(name)
        p.add_argument("name")
        if name == "save":
            p.add_argument("-m", "--message", default="work so far")
        if name in ("finish", "post"):
            p.add_argument("--report", required=True)
    args = top.parse_args(argv)
    if args.command == "next":
        return next_piece(args.kind)
    if args.command == "board":
        show_board()
        return 0
    if args.command == "back":
        for claim in board():
            if claim["name"] == args.name and claim["state"] != "back":
                claim["state"] = "back"
                update(claim, f"**{claim['name']}**: put back.")
        return 0
    claim = held(args.name)
    if (claim["kind"] == "review") != (args.command == "post"):
        sys.exit(f"astra: {args.name} is a {claim['kind']} piece; see `--help`")
    if args.command == "save":
        save(claim, args.message)
        update(claim)
    elif args.command == "finish":
        finish(claim, args.report)
    else:
        post(claim, args.report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
