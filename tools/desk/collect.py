#!/usr/bin/env python3
"""What the editor's desk shows: the texts that are not online yet with the state of each, and the numbers of the project.

    python3 tools/desk/collect.py <checkout> <folder>

<checkout> holds everything that is written, open pull requests included (tools/desk/gather.sh makes it). Writes
texts.json, state.json and c/<subject>.html (corrections to texts that are online, for snap.mjs) into <folder>. Reads the claims and
records of Astra's reviews from GitHub. Nothing private is read or written here: assignments live at the desk alone.
"""
import collections
import datetime
import html
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
checkout, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
os.chdir(checkout)
import astra  # noqa: E402
import astra_work  # noqa: E402

ONLINE = "origin/online"
FIRST_DAY = datetime.date(2026, 12, 25)
KINDS = {"reading": "Reading", "page": "Page", "treatise": "Treatise", "subject": "Subject", "arc": "Arc", "atlas": "Atlas",
         "guide": "Guide", "story": "Story of the day", "design": "Plan of an inquiry"}

# the families of atoms and the plan name some subjects differently; the desk uses the plan's names
SAME = {"Group theory": "Groups", "Ring theory": "Rings", "Categories": "Category theory", "Logic": "Logic and sets", "Universal algebra": "Algebras", "Number theory": "Numbers"}


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def plain(text):
    """The text as it is read: no addresses, no marks for notes. Formulas keep their $ and are set by snap.mjs."""
    text = re.sub(r"\[\^[^\]]+\]:?", "", re.sub(r"\[([^\]^][^\]]*)\]\([^)]*\)", r"\1", text))
    return re.sub(r"(?<![\w*])\*{1,2}([^*<>$]+)\*{1,2}(?![\w*])", r"<em>\1</em>", text)


def slug(text):
    return re.sub(r"\W+", "-", text.lower()).strip("-")


# ---- where a text belongs ----

levels = Path("docs/proposals/levels")
subject_of, treatise_of, inquiry_of, designs = {}, {}, {}, {}
for path in sorted((levels / "units").glob("*.yaml")):
    unit = yaml.safe_load(path.read_text())
    for treatise in unit.get("treatises", []):
        for inquiry in treatise["inquiries"]:
            subject_of[inquiry["id"]], treatise_of[inquiry["id"]] = unit["title"], treatise["title"]
for path in sorted((levels / "designs").glob("*.yaml")):
    designs[path.stem] = yaml.safe_load(path.read_text())
    for r in designs[path.stem].get("readings", []):
        if r.get("exists"):
            inquiry_of[r["exists"]] = path.stem
names = json.loads(Path("web/data/subjects.json").read_text())
keys = {s["key"]: s["title"] for s in names["subjects"]}
days = re.search(r"PLAN: PostId\[\] = \[(.*?)\]", Path("web/lib/days/days.ts").read_text(), re.S)
plan = re.findall(r'"(\w+)"', days[1])


def place(kind, name):
    """(subject, group, address on the site)"""
    if kind == "reading":
        inquiry = inquiry_of.get(name)
        return subject_of.get(inquiry, "Not in the plan"), designs[inquiry]["title"] if inquiry else "Readings", f"/read/{name}"
    if kind == "design":
        return subject_of.get(name, "Not in the plan"), "Plans of inquiries", f"/inquiry/{name}"
    if kind == "page":
        key = name.split(".")[0]
        said = keys.get(names["under"].get(key, key), key)
        return SAME.get(said, said), "Full pages", f"/atom/{name}"
    if kind == "story":
        day = FIRST_DAY + datetime.timedelta(plan.index(name.lower()))
        return "Page of the day", "Stories", f"/day/{day}"
    if kind == "guide":
        return "How to study", "Guides", f"/guide/{name}"
    return "Treatises and above", {"treatise": "Treatises", "subject": "Subjects"}.get(kind, "Arcs and atlas"), None


# ---- the state of each text ----

here, online = astra.Tree(git("rev-parse", "HEAD").strip()), astra.Tree(ONLINE)
claims, (read, _) = astra_work.board(), astra.records()
done = {(r["unit"], r["text"]) for r in read}
latest = {u: c for c in claims if c["kind"] == "review" for u in c["units"]}
present = {u: here.fingerprint(u) for u in here.units()}
before = {u: online.fingerprint(u) for u in online.units()}
pulls = {}
for p in json.loads(subprocess.run(["gh", "api", "repos/{owner}/{repo}/pulls?state=open&per_page=100"], capture_output=True, text=True, check=True).stdout):
    if not p["head"]["ref"].startswith("codex/") and not p["draft"]:
        pulls[p["number"]] = p
held = {}
for n, p in pulls.items():
    git("fetch", "-q", "origin", p["head"]["ref"])
    base = git("merge-base", "FETCH_HEAD", f"origin/{p['base']['ref']}").strip()
    for f in git("diff", "--name-only", "--diff-filter=A", base, "FETCH_HEAD").split("\n"):
        held.setdefault(f, n)


def review(unit):
    claim, fresh = latest.get(unit), (unit, present[unit]) in done
    if claim is None:
        return "read" if fresh else "unread"
    if claim["state"] == "working":
        return "reading"
    if claim.get("turn") != astra_work.CLOSED:
        return "talk"
    return "read" if fresh else "changed"


def unproved(files):
    return sum(len(re.findall(r"^\s+status: open\b", here.read(f), re.M)) for f in files if f.endswith((".yaml", ".json")))


texts = []
for unit in present:
    kind, name = unit.split(":")
    if kind not in KINDS or unit in before:
        continue
    subject, group, path = place(kind, name)
    also = [f"drills:{name}"] if f"drills:{name}" in present else []
    if kind == "design" and f"inquiry:{name}" in present and f"inquiry:{name}" not in before:
        also = [f"inquiry:{name}"]
    parts = here.parts(unit)
    states = [review(u) for u in [unit, *also]]
    state = next(s for s in ("unread", "reading", "talk", "changed", "read") if s in states)
    left = unproved(parts + [f for u in also for f in here.parts(u)])
    claim = latest.get(unit)
    title = re.search(r'^(?:title|question|name): *(.+)$', here.read(parts[0]), re.M)
    texts.append({
        "id": unit, "kind": kind, "subject": subject, "group": group, "path": path,
        "title": designs[name]["title"] if kind == "design" else title[1].strip("\"'") if title else name,
        "mark": "-".join(present[u][:10] for u in [unit, *also]),
        "review": state, "left": left, "ready": state == "read" and not left,
        "said": claim.get("said") if claim else None, "pull": held.get(parts[0]),
    })
texts.sort(key=lambda t: (list(KINDS).index(t["kind"]), t["subject"], t["group"], t["id"]))


# ---- corrections to what is online ----

changed = collections.defaultdict(list)
for unit in present:
    kind, name = unit.split(":")
    if kind in ("reading", "page") and unit in before and here.files[here.parts(unit)[0]] != online.files.get(online.parts(unit)[0]):
        changed[place(kind, name)[0]].append((kind, name, here.parts(unit)[0]))
(out / "c").mkdir(parents=True, exist_ok=True)
corrections = []
for subject, items in sorted(changed.items()):
    rows = []
    for kind, name, path in sorted(items):
        body = git("diff", "--word-diff=porcelain", r"--word-diff-regex=(\$[^$]+\$|[^[:space:]$])+", "-U0", ONLINE, "HEAD", "--", path)
        pieces, line = [], ""
        for l in body.split("\n"):
            if l.startswith(("@@", "diff", "index", "---", "+++", "\\")):
                continue
            if l == "~":
                pieces.append(line)
                line = ""
            elif l[:1] in ("+", "-"):
                line += f"<{'ins' if l[0] == '+' else 'del'}>{html.escape(l[1:])}</{'ins' if l[0] == '+' else 'del'}>"
            else:
                line += html.escape(l[1:])
        title = re.search(r"^title: *(.+)$", here.read(path), re.M)
        text = "".join(f"<p>{plain(p)}</p>" for p in pieces if p.strip())
        rows.append(f"<section><h2>{html.escape(title[1].strip(chr(39) + chr(34)) if title else name)}</h2>{text}</section>")
    name = slug(subject)
    (out / "c" / f"{name}.html").write_text(f'<main class="corrections"><h1>Corrections: {html.escape(subject)}</h1>{"".join(rows)}</main>')
    mark = astra.hashlib.sha256("".join(here.files[p] for *_, p in sorted(items)).encode()).hexdigest()[:20]
    states = collections.Counter(review(f"{k}:{n}") for k, n, _ in items)
    corrections.append({"id": f"corrections:{name}", "kind": "corrections", "subject": "Corrections to what is online", "group": "By subject",
                        "title": f"{subject}: {len(items)} text{'s' if len(items) > 1 else ''} corrected", "mark": mark,
                        "review": "read" if set(states) == {"read"} else "unread", "left": 0, "ready": set(states) == {"read"},
                        "minutes": max(1, round(sum(len(r) for r in rows) / 2500)), "path": None, "said": None, "pull": None,
                        "counts": dict(states)})


# ---- the project in numbers ----

library = astra_work.Library(astra_work.plan()["skip"])
lacks = collections.Counter()
for (at, _, kind), *_ in astra_work.uncertified(library, *astra_work.taken(claims)):
    lacks["pulls" if at < len(library.pulls) else "claims" if kind < 0 else astra_work.PROVED[kind]] += 1
rows = collections.defaultdict(lambda: collections.Counter())
for unit in before:
    if unit.startswith("reading:"):
        rows[place(*unit.split(":"))[0]]["online"] += 1
for t in texts:
    if t["kind"] == "reading":
        rows[t["subject"]]["ready" if t["ready"] else "waiting"] += 1
for name, design in designs.items():
    rows[subject_of.get(name, "Not in the plan")]["planned"] += sum(not r.get("exists") for r in design.get("readings", []))
atoms = [online.read(p) for p in online.atoms.values()]
proofs = [a for a in atoms if re.search(r"^kind: proof$", a, re.M)]
state = {
    "at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="minutes"),
    "online": {"sha": git("rev-parse", "--short", ONLINE).strip(), "at": git("log", "-1", "--format=%cI", ONLINE).strip(),
               "readings": sum(u.startswith("reading:") for u in before), "atoms": len(atoms), "proofs": len(proofs),
               "certified": sum(bool(re.search(r"^lean:", a, re.M)) for a in proofs)},
    "subjects": [{"name": s, **{k: c[k] for k in ("online", "ready", "waiting", "planned")}} for s, c in sorted(rows.items(), key=lambda x: -sum(x[1].values()))],
    "astra": {"working": [{"name": c["name"], "kind": c["kind"], "hours": round(astra_work.age(c), 1)} for c in claims if c["state"] == "working" and astra_work.holds(c, claims)],
              "day": sum(c["state"] == "done" and astra_work.age(c) < 24 for c in claims),
              "ours": sum(c["state"] == "done" and c.get("turn") == astra_work.OPUS and not astra_work.followed(c, claims) for c in claims),
              "theirs": sum(c["state"] == "done" and c.get("turn") == astra_work.ASTRA and not astra_work.followed(c, claims) for c in claims),
              "lacks": dict(lacks)},
    "pulls": [{"n": n, "title": re.sub(r"\s*\((?:waits?|open|sample|do not)[^)]*\)", "", p["title"]), "url": p["html_url"], "base": p["base"]["ref"],
               "texts": sum(t["pull"] == n for t in texts), "ready": sum(t["pull"] == n and t["ready"] for t in texts)} for n, p in sorted(pulls.items(), reverse=True)],
}
(out / "texts.json").write_text(json.dumps({"texts": texts + corrections}, indent=1))
(out / "state.json").write_text(json.dumps(state, indent=1))
print(collections.Counter((t["kind"], t["review"], bool(t["left"])) for t in texts + corrections))
