"""The tree of a release: the newest site and library, but each text only as the owner approved it.

What is held back keeps the version that is online, or stays away if it was never there:
- a text without a yes, with its bank of cases;
- the stories, which share one list and one look: those that are online change together, or none does. One that was never online can wait by
  itself: its day keeps its page, which leads to a reading until the story comes;
- an atom that claims something, is new or changed, and has no Lean certificate.
Everything else comes from the target, and what points to a text or an atom that is not there is left out.
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import astra  # noqa: E402
import astra_work  # noqa: E402

STORIES = ("web/components/days/", "web/lib/days/", "web/app/days.css", "web/tests/unit/days.test.ts", "web/tests/browser/day.spec.ts")
KEPT = ("library/drills/figures/", "library/pages/figures/")  # a text that is held back may still show an older drawing
CLAIMS = ("statement", "refuted-claim", "proof", "solution", "witness", "example")


def listing(sha):
    """{path: (mode, object)} of a whole commit."""
    out = {}
    for line in astra.git("ls-tree", "-r", "-z", sha).split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            mode, _, blob = meta.split()
            out[path] = (mode, blob)
    return out


def certified(tree):
    """The atoms that have a certificate, or whose proof has one."""
    sure = set()
    for name, path in tree.atoms.items():
        text = tree.read(path)
        if re.search(r"^lean:", text, re.M):
            sure |= {name, astra_work.target_of(text) or name}
    return sure


def held_atoms(old, new):
    """Atoms that say something new and have no certificate."""
    sure = certified(new)
    return [n for n, p in new.atoms.items() if n not in sure and new.files[p] != old.files.get(old.atoms.get(n))
            and astra_work.field("kind", new.read(p)) in CLAIMS]


def compose(old, new, yes):
    """(files, held texts, held atoms, faults). `yes` maps a text to the mark that was approved."""
    before, files = listing(old.sha), listing(new.sha)
    was, now = ({u: t.fingerprint(u) for u in t.units()} for t in (old, new))
    changed = {u for u in {*was, *now} if was.get(u) != now.get(u)}
    faults = [f"{u}: the yes was for {mark}, the target has {now.get(u, 'nothing')[:len(mark)]}" for u, mark in yes.items()
              if not now.get(u, "").startswith(mark)]
    held = sorted(changed - yes.keys())

    def back(paths):
        for path in paths:
            files.pop(path, None)
            if path in before:
                files[path] = before[path]

    for unit in held:
        kind, name = unit.split(":")
        both = [p for t, there in ((old, was), (new, now)) if unit in there for p in t.parts(unit)]
        back([*both, *([f"library/drills/banks/{name}.json"] if kind == "family" else [])])
    stories = {u for u in changed if u.startswith("story:")}
    if stories & set(held) & was.keys():
        if stories & yes.keys():
            faults.append("stories that are online change together: no yes for " + ", ".join(sorted(stories & set(held) & was.keys())))
        back([p for p in {*before, *files} if p.startswith(STORIES)])
    atoms = held_atoms(old, new)
    back([p for n in atoms for p in {new.atoms[n], old.atoms.get(n, new.atoms[n])}])
    for path in before.keys() - files.keys():
        if path.startswith(KEPT):
            files[path] = before[path]
    return files, held, atoms, faults


# ---- what points to texts ----

def untold(files, read, stories):
    """{path: new text} without the lines that name one of these stories, which wait. Each such line stands by itself:
    where the page fetches the story, and where the test of all stories expects it."""
    name = re.compile(r"\bstories/(?:" + "|".join(re.escape(s.removeprefix("story:")) for s in stories) + r")\b")
    out = {}
    for path in (p for p in files if stories and p.startswith(STORIES)):
        text = read(path)
        kept = "".join(line for line in text.splitlines(keepends=True) if not name.search(line))
        if kept != text:
            out[path] = kept
    return out


DESIGNS, UNITS, DEVELOPMENTS = "docs/proposals/levels/designs/", "docs/proposals/levels/units/", "library/developments/"
ORDER = "docs/proposals/levels/order.yaml"


OUTLINE = ("id", "question", "role", "exists", "atoms")  # what the plan tells of a reading whose design is held back


def without_links(design, known=None):
    """A design, but for which of its readings are written. Two designs that agree in this say the same.

    With the ids of the readings that were `known`, a written one that is new and has no more than an outline is left out."""
    added = lambda r: known is not None and r["id"] not in known and r.get("exists") and set(r) <= set(OUTLINE)  # noqa: E731
    return {**design, "readings": [{k: v for k, v in r.items() if k != "exists"} for r in design.get("readings") or [] if not added(r)]}


def link(files, read, target, targets, before):
    """({path: new text}, readings without a place) so that each reading stands in the plan although its design is held back.

    Where the design online has a place for the reading, it is only named there. If it has none, the reading stands there with
    its question, after the one that it follows in the target. Where no design is online, the outline of the inquiry gets its
    question and the reading with its own. `target` reads a file of the target, `targets` are its paths."""
    data = lambda read, path: yaml.safe_load(read(path))  # noqa: E731
    here = lambda r: r.get("exists") and f"{DEVELOPMENTS}{r['exists']}.md" in files  # noqa: E731
    brief = lambda r: {k: r[k] for k in OUTLINE if k in r}  # noqa: E731
    out, outline = {}, {}
    for path in (p for p in targets if p.startswith(DESIGNS) and p.endswith(".yaml")):
        new = data(target, path)
        written = {r["id"]: r for r in new.get("readings") or [] if here(r)}
        if path not in files:
            outline[Path(path).stem] = {"question": new["question"], "readings": [brief(r) for r in written.values()]}
            continue
        own = data(read, path)
        readings = [{**r, "exists": written[r["id"]]["exists"]} if r["id"] in written else r for r in own.get("readings") or []]
        order = [r["id"] for r in new.get("readings") or []]
        for i, r in written.items():
            at = {r["id"]: k for k, r in enumerate(readings)}
            if i not in at:
                readings.insert(1 + max((at[j] for j in order[:order.index(i)] if j in at), default=-1), brief(r))
        if readings != (own.get("readings") or []):
            out[path] = dump({**own, "readings": readings})
    known = {q["id"]: q for p in before.files if p.startswith(UNITS) for t in data(before.read, p)["treatises"] for q in t["inquiries"]}
    for path in (p for p in files if p.startswith(UNITS)):
        unit, touched = data(read, path), False
        for part in unit["treatises"]:
            for i, q in enumerate(part["inquiries"]):
                if q["id"] in outline:
                    more, old, touched = outline.pop(q["id"]), known.get(q["id"], {}), True
                    ids = {r["id"] for r in more["readings"]}
                    part["inquiries"][i] = {**q, "question": more["question"], **old,
                                            "readings": [*more["readings"], *(r for r in old.get("readings") or [] if r["id"] not in ids)]}
        if touched:
            out[path] = dump(unit)
    return out, sorted(r["exists"] for q in outline.values() for r in q["readings"])


def dump(value):
    return yaml.safe_dump(value, allow_unicode=True, sort_keys=False, width=1000)


def trim(files, read):
    """{path: new text} for the traced order of the plan and for the questions, steps and paths of /next, without those whose
    reading, question or atom is not there."""
    data = lambda path: yaml.safe_load(read(path))  # noqa: E731
    under = lambda folder: sorted(p for p in files if p.startswith(folder) and p.endswith(".yaml"))  # noqa: E731
    designs = {Path(p).stem: data(p) for p in under(DESIGNS)}
    planned = {f"{q['id']}/{r['id']}" for p in under(UNITS) for t in data(p)["treatises"] for q in t["inquiries"]
               for r in designs.get(q["id"], q).get("readings") or []}
    atoms = {Path(p).stem for p in under("library/atoms/")}
    drills = {i["id"] for p in under("library/drills/") if p.count("/") == 2 for pile in (data(p) or {}).get("piles", []) for i in pile["items"] if "id" in i}
    written = {Path(p).stem for p in files if re.fullmatch(r"library/developments/[^/]+\.md", p)}
    out, placed = {}, set()
    if ORDER in files:  # one line for each link, so the file is not written anew
        kept, there = [], True
        for line in (was := read(ORDER)).splitlines(keepends=True):
            name = re.match(r"( *)([\w-]+/[\w-]+):", line)
            if name and not name[1]:
                there = name[2] in planned
            if there and (not name or name[2] in planned):
                kept.append(line)
        if "".join(kept) != was:
            out[ORDER] = "".join(kept)

    def asked(q):
        return q["drill"] in drills if "drill" in q else q["check"].rpartition(".check-")[0] in written

    def write(path, was, value):
        if was != value:
            out[path] = dump(value)

    for path in (p for p in under("library/placement/") if p.count("/") == 2):
        file = data(path)
        kept = {r: ok for r, qs in file["readings"].items() if r in planned and (ok := [q for q in qs if asked(q)])}
        placed |= kept.keys()
        write(path, file, {**file, "readings": kept})
    for path in under("library/placement/steps/"):
        file = data(path)
        fits = lambda s: (s["to"] in planned if "/" in s["to"] else s["to"] in atoms) and placed.issuperset(s.get("after", []))  # noqa: E731
        write(path, file, {k: {r: ok for r, steps in v.items() if r in placed and (ok := [s for s in steps if fits(s)])}
                           if k in ("deepen", "expand") else v for k, v in file.items()})
    for path in under("library/paths/"):
        file, paths = data(path), []
        for one in file["paths"]:
            stations = [{**s, "read": ok} for s in one["stations"] if (ok := [r for r in s["read"] if r in placed])]
            if len(stations) == len(one["stations"]):  # a path with a station missing tells its story with a hole
                paths.append({**one, "stations": stations})
        write(path, file, {**file, "paths": paths})
    return out


def wants(made, target, yes):
    """Approved texts that show or link to something which the target has and the release does not."""
    atoms, readings = target.atoms.keys() - made.atoms.keys(), target.beside.keys() - made.beside.keys()
    families = {u[7:] for u in {*target.units()} - {*made.units()} if u.startswith("family:")}
    out = []
    for unit in sorted(yes):
        text = "\n".join(made.read(p) for p in made.parts(unit) if not p.endswith(".svg"))
        words = set(re.findall(r"[\w-]+(?:\.[\w-]+)+", text))
        missing = sorted(words & (atoms | readings)) + sorted(families & set(re.findall(r"\bfamily: *([\w-]+)", text)))
        if missing:
            out.append(f"{unit}: {', '.join(missing)}")
    return out


def nowhere(files, read):
    """Links written into the site itself, as in its footer, that lead to a text which is not in the release."""
    link = re.compile(r"""["'`]/(guide|read|treatise|subject|arc|atlas)/([a-z][\w.-]*)(?=["'`#?])""")
    out = set()
    for path in (p for p in files if p.startswith(("web/app/", "web/components/", "web/lib/")) and p.endswith((".ts", ".tsx"))):
        for kind, name in link.findall(read(path)):
            kept = astra.KINDS["reading" if kind == "read" else kind]
            if f"{kept}/{name}.{astra.ENDS['reading' if kind == 'read' else kind]}" not in files:
                out.add(f"{path}: /{kind}/{name}")
    return sorted(out)


def commit(files, trimmed, parent, title):
    """A commit on top of `parent` with exactly these files. No checkout is touched."""
    run = lambda *args, text=None, **env: subprocess.run(["git", "-C", str(astra.ROOT), *args], input=text, capture_output=True, text=True,  # noqa: E731
                                                         check=True, env={**os.environ, **env}).stdout.strip()
    files = {**files, **{p: (files[p][0], run("hash-object", "-w", "--stdin", text=body)) for p, body in trimmed.items()}}
    with tempfile.TemporaryDirectory() as folder:
        index = {"GIT_INDEX_FILE": f"{folder}/index"}
        run("update-index", "--index-info", text="".join(f"{mode} {blob}\t{path}\n" for path, (mode, blob) in files.items()), **index)
        tree = run("write-tree", **index)
    return run("commit-tree", tree, "-p", parent, "-m", title)
