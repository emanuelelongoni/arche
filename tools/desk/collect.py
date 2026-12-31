#!/usr/bin/env python3
"""What the editor's desk shows: the texts that are not online yet with the state of each, and the numbers of the project.

    python3 tools/desk/collect.py <checkout> <file>

<checkout> holds everything that is written, open pull requests included (tools/desk/prepare.mjs makes it). Writes one JSON
file: the texts that wait, with what changed in those that are online already; every unit of the plan on its level, 0 to 6;
and the numbers. Reads the claims and records of Astra's reviews from GitHub.
"""
import collections
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
checkout, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
os.chdir(checkout)
import astra  # noqa: E402
import astra_work  # noqa: E402
import release  # noqa: E402
import release_tree  # noqa: E402
import single  # noqa: E402
import verify  # noqa: E402

ONLINE = "origin/online"
FIRST_DAY = datetime.date(2026, 12, 25)
JUDGED = "This is not mathematics, so you judge it yourself."  # tools/desk/beyond.yaml
KINDS = {"reading": "Reading", "page": "Page", "treatise": "Treatise", "subject": "Subject", "arc": "Arc", "atlas": "Atlas",
         "guide": "Guide", "story": "Story of the day", "inquiry": "Inquiry", "design": "Plan of an inquiry"}

# the families of atoms and the plan name some subjects differently; the desk uses the plan's names
SAME = {"Group theory": "Groups", "Ring theory": "Rings", "Categories": "Category theory", "Logic": "Logic and sets", "Universal algebra": "Algebras", "Number theory": "Numbers"}


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def plain(text):
    """The text as it is read: no addresses, no marks for notes. Formulas keep their $ and are set by the desk."""
    text = re.sub(r"^(raised|mathematics-changed|mathematics|checks|commission):.*\n", "", text, flags=re.M)
    text = re.sub(r"^::live (?:.*/)?([\w-]+).*$", lambda m: f"A tool to try: {m[1].replace('-', ' ')}", text, flags=re.M)
    text = re.sub(r"\[\^[^\]]+\]:?", "", re.sub(r"\[([^\]^][^\]]*)\](?:\([^)]*\)|\[\^[^\]]*\])", r"\1", text))
    return re.sub(r"(?<![\w*])\*{1,2}([^*$]+)\*{1,2}(?![\w*])", r"\1", text)


def prose(text):
    """What a reader sees of a story, which is written as a component: no imports, tags or addresses."""
    text = re.sub(r"^(import .*|export .*|\s*of=.*|\s*(return \(|\);?|\}))$", "", text, flags=re.M)
    text = re.sub(r"^\s*(?:title|lead|trust)=\"(.*)\"$", r"\1", text, flags=re.M)
    text = re.sub(r"\{\" \"\}|&nbsp;", " ", re.sub(r"\{/\*.*?\*/\}", "", text, flags=re.S))
    text = re.sub(r"</?[A-Za-z][^<>]*>|</?>", "", text)
    return "\n".join(line.strip() for line in text.split("\n") if re.search(r"\w{2}", line) and not re.fullmatch(r"\s*\w+=\{", line))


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
    if kind == "inquiry":
        return subject_of.get(name, "Not in the plan"), "Inquiries", f"/inquiry/{name}"
    if kind == "page":
        key = name.split(".")[0]
        said = keys.get(names["under"].get(key, key), key)
        return SAME.get(said, said), "Full pages", f"/atom/{name}"
    if kind == "story":
        day = FIRST_DAY + datetime.timedelta(plan.index(name.lower()))
        return "Page of the day", "Stories", f"/day/{day}"
    if kind == "guide":
        return "How to study", "Guides", f"/guide/{name}"
    return "Treatises and above", {"treatise": "Treatises", "subject": "Subjects"}.get(kind, "Arcs and atlas"), f"/{kind}/{name}"


# ---- the state of each text ----

def title_of(path, name):
    """The title of a text. A full page has that of its atom."""
    path = here.atoms.get(name, path)
    found = re.search(r"^(?:title|question|name): *(.+)$|^\s*title=(\".+\")$", here.read(path), re.M)
    return (found[1] or found[2]).strip("\"'") if found else name


here, online, ahead = astra.Tree(git("rev-parse", "HEAD").strip()), astra.Tree(ONLINE), astra.Tree(astra.AHEAD)
claims, (read, _) = astra_work.board(), astra.records()
done = verify.reads(read)
latest = {u: c for c in claims if c["kind"] == "review" for u in c["units"]}
alone = {u: found for found in single.reviews(out.parent / "single.json").values() for u in found["marks"]}  # on pull requests of one text
present = {u: here.fingerprint(u) for u in here.units()}
before = {u: online.fingerprint(u) for u in online.units()}


def in_chapters(tree):
    """The inquiries in the new form: a text of several chapters. It is one unit, and its plan is no text for the owner any more."""
    return {f"inquiry:{m[1]}" for m in (re.fullmatch(r"library/inquiries/([\w-]+)/text\.md", p) for p in tree.files) if m}


written = in_chapters(here)
planned_only = {u for u in present if u.startswith("inquiry:")} - written  # assignments of the old form: they are read with the plan
CLAIMS = "mathematics.yaml"
replaced = {f"design:{u.partition(':')[2]}" for u in written}
renewed = written - in_chapters(online)
before = {u: mark for u, mark in before.items() if u not in renewed}  # the old form was another text
pulls = {}
for p in astra_work.pulls_open():
    if not p["head"]["ref"].startswith("codex/") and not p["base"]["ref"].startswith("claude/review-"):  # as in prepare.mjs
        pulls[p["number"]] = p
drafts = {n for n, p in pulls.items() if p["draft"]}
held, touched, unready, coded = {}, {}, set(), set()  # which open pull request adds a file, and which changes it last; files that a draft changes; those that change the site itself too
refs = {p[end]["ref"] for p in pulls.values() for end in ("head", "base")}
if refs:
    git("fetch", "-q", "origin", *[f"+refs/heads/{r}:refs/remotes/origin/{r}" for r in sorted(refs)])
gathered = set(git("rev-list", "HEAD", "--not", astra.AHEAD).split())
for n, p in sorted(pulls.items(), key=lambda x: (not x[1]["draft"], x[0])):  # as in prepare.mjs
    head = f"origin/{p['head']['ref']}"
    base = git("merge-base", head, f"origin/{p['base']['ref']}").strip()
    if gathered.isdisjoint(git("rev-list", f"{base}..{head}").split()):
        continue  # it was left out, so nothing of it is in the shown wording
    for row in git("diff", "--no-renames", "--name-status", base, head).splitlines():
        how, f = row.split("\t", 1)
        if how == "A":
            held[f] = n
        touched[f] = n
        if p["draft"]:
            unready.add(f)
    if git("diff", "--name-only", f"origin/main...{head}", "--", "web/").strip() and git("diff", "--name-only", f"{astra.AHEAD}...{head}", "--", "web/").strip():
        coded.add(n)


def review(unit):
    claim, fresh = latest.get(unit), (unit, present[unit]) in done
    own = alone.get(unit)
    if own and fresh and verify.when(done[unit, present[unit]]) > verify.when(own["url"]):
        own = None  # the ledger has the last word on this wording
    if own:
        return "talk" if not own["settled"] else "read" if fresh or own["marks"][unit] == present[unit] else "changed"
    if claim is None:
        return "read" if fresh else "unread"
    if claim["state"] == "working":
        return "reading"
    if claim.get("turn") != astra_work.CLOSED:
        return "talk"
    return "read" if fresh else "changed"


def spoken(unit):
    """Where Astra's last review of a text stands."""
    return alone[unit]["url"] if unit in alone else (latest.get(unit) or {}).get("said")


# ---- what Lean has checked ----

certified, proofs_of = set(), collections.defaultdict(list)  # atoms with a certificate of their own; statement: its proofs
kind_of = {}
for name, path in here.atoms.items():
    body = here.read(path)
    kind_of[name] = astra_work.field("kind", body)
    if re.search(r"^lean:", body, re.M):
        certified.add(name)
    if aim := astra_work.target_of(body):
        proofs_of[aim].append(name)


def lean(files):
    """What the text itself claims and what it takes from the library, each with and without a certificate."""
    own = [here.read(f) for f in files if f.endswith((".yaml", ".json"))]
    claims = sum(len(re.findall(r"^\s+status: certified\b", t, re.M)) for t in own)
    claims += sum(len(json.loads(here.read(f))) for f in files if "/certificates/" in f)
    names = {w for f in files if not f.endswith(".svg") for w in re.findall(r"[a-z][\w-]*(?:\.[\w-]+)+", here.read(f))}
    used = {n for n in names if kind_of.get(n) in ("statement", "refuted-claim", "proof")}
    sure = {n for n in used if n in certified or any(p in certified for p in proofs_of[n])}
    return {"claims": claims, "open": sum(len(re.findall(r"^\s+status: open\b", t, re.M)) for t in own),
            "used": len(used), "bare": [{"id": n, "title": title_of(None, n)} for n in sorted(used - sure)]}


# ---- what rests while it is reworked ----

unraised = {u for u in present if u.startswith("reading:") and not re.search(r"^raised: *\S", here.read(here.parts(u)[0]).split("\n---", 1)[0], re.M)}
rests = dict.fromkeys(unraised, "This reading gets the new design first.")
listed = Path("tools/desk/resting.yaml")
for entry in yaml.safe_load(listed.read_text()) or [] if listed.exists() else []:
    for name in entry["texts"]:
        rests |= {u: entry["why"] for u in present if (u.startswith(name[:-1]) if name.endswith("*") else u == name)}


# ---- what lies beyond mathematics ----

def order_of(unit):
    """Readings stand in the order of their inquiry."""
    name = unit.partition(":")[2]
    row = [r.get("exists") for r in designs.get(inquiry_of.get(name), {}).get("readings", [])]
    return row.index(name) if name in row else len(row), name


def named(pattern):
    return sorted((u for u in present if (u.startswith(pattern[:-1]) if pattern.endswith("*") else u == pattern)), key=order_of)


listed = Path("tools/desk/beyond.yaml")
fields = yaml.safe_load(listed.read_text()) if listed.exists() else []
beyond = {}  # text: its field
for f in fields:
    for part in f["parts"]:
        part["texts"] = [u for pattern in part.pop("units", []) for u in named(pattern) if u not in before and u not in replaced]
        beyond |= dict.fromkeys(part["texts"], f["field"])
rests = {u: why for u, why in rests.items() if u not in beyond}


# ---- what takes something on trust ----

TRUST = re.compile(r"\btrust=\"[^\"]*\"|\{T\d*:[^}]*|\bon trust\b", re.I)
listed = Path("tools/desk/on-trust.yaml")
rule = yaml.safe_load(listed.read_text()) if listed.exists() else {}
shown = {u for entry in rule.get("show") or [] for u in entry["texts"]}
trusting = {}  # text: the places
for u in present:
    if u.split(":")[0] in KINDS.keys() - {"design"} and u not in before and u not in beyond and u not in shown and u not in planned_only | replaced:
        said = [here.read(f) for f in here.parts(u) if f.endswith((".md", ".tsx", ".yaml"))]
        if found := [" ".join(t[max(0, m.start() - 80):m.end() + 160].split()) for t in said for m in TRUST.finditer(t)]:
            trusting[u] = found
for entry in rule.get("wait") or []:
    trusting |= {u: [*trusting.get(u, []), entry["why"]] for u in entry["texts"] if u in present and u not in before}
rests |= {u: f"It takes something on trust, in {len(found)} {'place' if len(found) == 1 else 'places'}. That is proved first, in units of its own." for u, found in trusting.items() if u not in rests}


def place_of(unit):
    """(title, address) of a text without a page of its own: exercises are called after the page where they stand."""
    kind, name = unit.split(":")
    if kind == "drills" and f"reading:{name}" in present:
        return f"Exercises: {title_of(main_file(f'reading:{name}'), name)}", f"/read/{name}"
    if kind == "drills" and name in here.atoms:
        return f"Exercises: {title_of(None, name)}", f"/atom/{name}"
    return title_of(main_file(unit), name), None


def files_of(units):
    """The files of a text, with the list of certificates that a page above the inquiries keeps beside it."""
    files = [f for u in units for f in here.parts(u)]
    # The notes of an inquiry name the atoms that prove it; its list of claims has what no atom says.
    files += [f for u in units if u in written for f in (f"library/inquiries/{u.partition(':')[2]}/{n}" for n in ("notes.md", CLAIMS)) if f in here.files]
    beside = [f"{astra.KINDS[k]}/certificates/{n}.json" for k, n in (u.split(":") for u in units)]
    return list(dict.fromkeys(files + [f for f in beside if f in here.files]))


unproved = set(release_tree.held_atoms(online, here))  # they stay behind although their family goes


def needs(units):
    """What a text needs that is not online: readings that it shows, families of the library with new entries, and single
    entries that no release can take. A plain link to a reading waits for nothing (`wants` in tools/release_tree.py)."""
    said = "\n".join(here.read(p) for u in units for p in here.parts(u) if not p.endswith(".svg"))
    words = set(re.findall(r"[\w-]+(?:\.[\w-]+)+", said))
    readings = {f"reading:{r}" for r in set(re.findall(r"[\w-]+(?:\.[\w-]+)+", release_tree.LINK.sub("]", said))) & (here.beside.keys() - online.beside.keys())}
    fresh = words & (here.atoms.keys() - online.atoms.keys())
    families = {f"atom:{a}" if a in unproved else f"entries:{here.atoms[a].split('/')[2]}" for a in fresh}
    drilled = {f"family:{f}" for f in re.findall(r"\bfamily: *([\w-]+)", said)} & present.keys() - before.keys()
    return sorted((readings | families | drilled) - set(units))


def main_file(unit):
    """The file that holds the words. A story keeps its drawings in another one."""
    return next(f for f in here.parts(unit) if (f.endswith("/text.md") if unit in written else "/pictures/" not in f))


# ---- the route of each text to the site (docs/releases/README.md) ----

rules, batches = release.load("routes.yaml"), release.load("batches.yaml") or []
drawn = {u for b in batches for u in b["drawn"]}


def triage(unit, changed=None):
    """The route with its reason, whether the owner is asked to read the text, and what a house reader left for them."""
    found = release.note(unit)
    fresh = found if found and found["text"] == present[unit] else None
    route, why, batch = release.route(unit, rules, batches, fresh, changed)
    return {"route": route, "why": why, "batch": batch, "asked": route == "yours" or unit in drawn,
            "look": (fresh or {}).get("look") or [], "house": route == "automatic" or bool(fresh)}


def finished(text):
    """Nothing is missing any more: certificates, those of the library included, Astra's review, the reading for the house style."""
    return not text.get("beyond") and text["review"] == "read" and text["house"] and not (text["lean"]["open"] or text["lean"]["bare"] or text["lean"].get("unlisted") or text["draft"] or text["rests"])


texts, covered = [], set()
for unit in present:
    kind, name = unit.split(":")
    if kind not in KINDS or unit in before or unit in planned_only | replaced:
        continue
    subject, group, path = place(kind, name)
    also = [f"drills:{name}"] if f"drills:{name}" in present else []
    if kind == "design" and f"inquiry:{name}" in present and f"inquiry:{name}" not in before:
        also = [f"inquiry:{name}"]
    file = main_file(unit)
    states = [review(u) for u in [unit, *also]]
    state = next(s for s in ("unread", "reading", "talk", "changed", "read") if s in states)
    proved = lean(files_of([unit, *also]))
    if unit in written:
        proved["unlisted"] = f"library/inquiries/{name}/{CLAIMS}" not in here.files
    texts.append({
        "id": unit, "kind": kind, "subject": subject, "group": group, "path": path,
        "title": designs[name]["title"] if kind == "design" else title_of(file, name),
        "mark": "-".join(present[u][:10] for u in [unit, *also]),
        "review": state, "lean": proved, "rests": rests.get(unit),
        "said": spoken(unit), "pull": held.get(file), "draft": held.get(file) in drafts, "code": held.get(file) in coded, "needs": needs([unit, *also]), **triage(unit),
    })
    if unit in trusting:
        texts[-1]["trust"] = trusting[unit]
    if unit in beyond:
        texts[-1] |= {"beyond": beyond[unit], "draft": False, "needs": [], "route": "yours", "why": JUDGED, "batch": None, "asked": True, "look": []}
    covered |= {unit, *also}
# The trees of tools/astra.py hold only what is checked, so the proposals are asked for by themselves.
sheets = {path: blob.split()[2] for blob, path in (row.split("\t") for row in git("ls-tree", "-r", "-z", "HEAD", "docs/proposals/").split("\0") if row)}
for f in fields:
    for part in f["parts"]:
        for page in part.pop("pages", []):
            file = page["file"]
            if file not in sheets:
                continue
            # A page with scripts, records or pictures beside it changes when one of them does.
            parts = [file] if file.endswith(".md") else sorted(p for p in sheets if p.startswith(f"{file.rpartition('/')[0]}/"))
            unit = f"beyond:{slug(re.sub(r'^docs/proposals/|/(build|index)[.]\w+$|[.]\w+$', '', file))}"
            part["texts"].append(unit)
            texts.append({
                "id": unit, "kind": "beyond", "beyond": f["field"], "subject": f["field"], "group": part["name"], "path": f"/_desk/page/{file}", "file": file,
                "title": page["title"], "says": page["says"], "mark": hashlib.sha256("".join(sheets[p] for p in parts).encode()).hexdigest()[:10],
                "review": "unread", "lean": {"claims": 0, "open": 0, "used": 0, "bare": []}, "rests": None, "said": None, "pull": held.get(file), "draft": False,
                "needs": [], "route": "yours", "why": JUDGED, "batch": None, "asked": True, "look": [], "house": False,
            })
KINDS["beyond"] = "Page"
texts.sort(key=lambda t: (list(KINDS).index(t["kind"]), t["subject"], t["group"], t["id"]))


# ---- corrections to what is online ----

def changes(path, was, now):
    """What changed since it went online: paragraphs, each a list of [how, words], how being "=", "+" or "-"."""
    with tempfile.TemporaryDirectory() as folder:
        old, new = Path(folder, "old"), Path(folder, "new")
        read = prose if path.endswith(".tsx") else plain
        old.write_text(read(was))
        new.write_text(read(now))
        # Leaves with 1 when the files differ, so git() would take it for a failure.
        body = subprocess.run(["git", "diff", "--no-index", "--word-diff=porcelain", r"--word-diff-regex=(\$[^$]+\$|[^[:space:]$])+", "-U0", old, new], capture_output=True, text=True).stdout
    out, line = [], []
    for row in body.split("\n"):
        if row.startswith(("@@", "diff", "index", "---", "+++", "\\")):
            continue
        if row == "~":
            out.append(line)
            line = []
        elif row:
            line.append(["=" if row[0] == " " else row[0], row[1:]])
    return [p for p in out if any(words.strip() for _, words in p)]


corrected = []
for unit in present:
    if unit.split(":")[0] not in KINDS or unit.startswith("design:") or unit not in before or unit in planned_only:
        continue
    if any(here.files[f] != online.files.get(f) for f in here.parts(unit) if f.endswith((".md", ".tsx"))):
        corrected.append((unit, main_file(unit)))
# The trees read through one process each, so the texts are read first, and only the comparing runs side by side.
with ThreadPoolExecutor(os.cpu_count() or 2) as pool:
    compared = list(pool.map(lambda x: changes(*x), [(path, online.read(path), here.read(path)) for _, path in corrected]))
for (unit, path), what in zip(corrected, compared):
    kind, name = unit.split(":")
    subject, _, address = place(kind, name)
    also = [f"drills:{name}"] if f"drills:{name}" in present else []
    state, proved = review(unit), lean(files_of([unit, *also]))
    pull = touched.get(path) if here.files[path] != ahead.files.get(path) else None  # None: it is in the working branch already
    size = release.share_changed(what, (prose if path.endswith(".tsx") else plain)(here.read(path)))
    texts.append({"id": unit, "kind": kind, "subject": "Corrections to what is online", "group": subject, "path": address, "title": title_of(path, name),
                  "mark": present[unit][:10], "review": state, "lean": proved, "rests": rests.get(unit),
                  "said": spoken(unit),
                  "pull": pull, "draft": pull is not None and path in unready, "changes": what, "needs": needs([unit, *also]), **triage(unit, size)})
    covered.add(unit)

for t in texts:
    t["ready"] = finished(t)

# What has no page of its own at the desk: exercises, and plans that changed. They go online with the texts they belong to.
beside = [{"id": u, "mark": present[u][:10], **dict(zip(("title", "path"), place_of(u))), "route": "automatic", "why": rules["kinds"][u.split(":")[0]]["why"], "new": u not in before, "needs": needs([u]),
           "ready": review(u) == "read" and not lean(files_of([u]))["open"] and u not in rests}
          for u in present if u.split(":")[0] in ("drills", "family") and u not in covered and before.get(u) != present[u]]


def made_of():
    """The commits that everything here was made from, so that a hand-off can be made again later (again.mjs)."""
    base = "origin/claude/inquiry-uniform-fibres"
    rows = [row.split() for row in git("rev-list", "--first-parent", "--reverse", "--parents", "HEAD", f"^{base}").splitlines()]
    root = rows[0][1] if rows else git("rev-parse", "HEAD").strip()
    return {"online": online.sha, "main": git("rev-parse", "origin/main").strip(), "base": git("rev-parse", base).strip(),
            "root": root, "heads": [r[2] for r in rows if len(r) == 3]}


made = made_of()  # just before the groups, which are taken from the same main and working branch
# What a release brings besides texts, in groups (tools/release_tree.py).
try:
    groups = release_tree.groups(online, here)
    if any(g["id"] == "site:web" for g in groups):  # texts in a form that the site online does not show yet
        framed = set(release_tree.frame(release_tree.listing(online.sha), release_tree.listing(release_tree.merged()), {t["id"] for t in texts}))
        for t in texts:
            t["needs"] += ["site:web"] * (t["id"] in framed)
except SystemExit as error:  # main and the working branch do not merge by themselves: the texts are shown all the same
    print(error, file=sys.stderr)
    groups = []


# ---- every unit of the plan, on its level ----

waits = {t["id"]: "ready" if t.get("beyond") or t["ready"] and t["asked"] else "passing" if t["ready"] else "rework" if t["rests"] else "waiting" for t in texts if "changes" not in t}


def level(kind, planned):
    """The written units of a kind with their state, and the planned ones, given as (name in the plan, title, subject)."""
    units, taken = [], set()
    for unit in present:
        if unit.split(":")[0] != kind:
            continue
        name = unit.split(":")[1]
        if unit in replaced:
            unit = f"inquiry:{name}"
        head = here.read(main_file(unit)).split("\n---", 1)[0]
        said = dict(re.findall(r"^(subject|treatise|arc|turn): *(.+)$", head, re.M))
        title = designs[name]["title"] if unit.startswith("design:") else title_of(main_file(unit), name)
        subject = said.get("subject") or place(kind, name)[0]
        subject = title if kind == "subject" else "Logic and sets" if subject == "Logic" else subject
        taken |= {name, said.get(kind if kind != "atlas" else "turn", name)}
        units.append({"title": title, "subject": subject, "state": "online" if unit in before else waits[unit], "path": place(kind, name)[2], "id": unit})
    return units + [{"title": t, "subject": s, "state": "planned"} for n, t, s in planned if n not in taken]


plans = [yaml.safe_load(p.read_text()) for p in sorted((levels / "units").glob("*.yaml"))]
above = yaml.safe_load((levels / "arcs.yaml").read_text())
wanted = []  # the readings that nobody has written
for unit in plans:
    for treatise in unit.get("treatises", []):
        for inquiry in treatise["inquiries"]:
            source = designs.get(inquiry["id"], inquiry)
            wanted += [(None, r["question"], unit["title"]) for r in source.get("readings", []) if not r.get("exists")]
by_level = [
    {"n": 6, "name": "Atlas", "says": "one question put to every subject", "units": level("atlas", [(t["id"], t["title"], "Mathematics") for t in above["turns"]])},
    {"n": 5, "name": "Arcs", "says": "one idea through several subjects", "units": level("arc", [(a["id"], a["title"], "Mathematics") for a in above["arcs"]])},
    {"n": 4, "name": "Subjects", "says": "a field, its history and its neighbours", "units": level("subject", [(u["id"], u["title"], u["title"]) for u in plans])},
    {"n": 3, "name": "Treatises", "says": "one argument beside one scene", "units": level("treatise", [(t["id"], t["title"], u["title"]) for u in plans for t in u.get("treatises", [])])},
    {"n": 2, "name": "Inquiries", "says": "a few readings round one question", "units": level("design", [(i["id"], i.get("question", i["id"]), u["title"]) for u in plans for t in u.get("treatises", []) for i in t["inquiries"]])},
    {"n": 1, "name": "Readings", "says": "one question, answered on a page", "units": level("reading", wanted)},
    {"n": 0, "name": "Full pages", "says": "one statement or definition, taught", "units": level("page", [])},
]


# ---- the numbers ----

def atoms_of(tree):
    found = [tree.read(p) for p in tree.atoms.values()]
    proofs = [a for a in found if re.search(r"^kind: proof$", a, re.M)]
    return {"atoms": len(found), "proofs": len(proofs), "certified": sum(bool(re.search(r"^lean:", a, re.M)) for a in proofs)}


astra_work.refresh()  # Library asks for the open pull requests again, and one may have been opened since the first fetch
library = astra_work.Library(astra_work.plan()["skip"])
lacks = collections.Counter()
for (at, _, kind), *_ in astra_work.uncertified(library, *astra_work.taken(claims)):
    lacks["pulls" if at < len(library.pulls) else "claims" if kind < 0 else astra_work.PROVED[kind]] += 1
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(json.dumps({
    "at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="minutes"),
    "texts": texts,
    "rests": rests,
    "beyond": [f for f in fields if any(part["texts"] for part in f["parts"])],
    "beside": beside,
    "groups": groups,
    "made": made,
    "batches": [{**b, "day": str(b["day"])} for b in batches],
    "names": {u: place_of(u)[0] for u in present},
    "levels": by_level,
    "atoms": {"online": atoms_of(online), "written": atoms_of(here)},
    "online": {"sha": git("rev-parse", "--short", ONLINE).strip(), "at": git("log", "-1", "--format=%cI", ONLINE).strip()},
    "astra": {"working": sum(c["state"] == "working" and bool(astra_work.holds(c, claims)) for c in claims),
              "day": sum(c["state"] == "done" and astra_work.age(c) < 24 for c in claims),
              "ours": sum(c["state"] == "done" and c.get("turn") == astra_work.OPUS and not astra_work.followed(c, claims) for c in claims),
              "lacks": dict(lacks)},
    "pulls": [{"n": n, "title": re.sub(r"\s*\((?:waits?|open|sample|do not)[^)]*\)", "", p["title"]), "url": p["html_url"],
               "texts": sum(t["pull"] == n for t in texts), "ready": sum(t["pull"] == n and t["ready"] for t in texts)} for n, p in sorted(pulls.items(), reverse=True)],
}))
print(collections.Counter((t["kind"], t["review"], bool(t["lean"]["open"])) for t in texts))
for one in by_level:
    print(one["n"], one["name"], dict(collections.Counter(u["state"] for u in one["units"])))
