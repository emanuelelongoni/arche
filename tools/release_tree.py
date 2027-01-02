"""The tree of a release: the newest site and library, but each text only as the owner approved it.

What is held back keeps the version that is online, or stays away if it was never there:
- a text without a yes, with its bank of cases;
- the stories, which share one list and one look: those that are online change together, or none does. One that was never online can wait by
  itself: its day keeps its page, which leads to a reading until the story comes;
- an atom that claims something, is new or changed, and has no Lean certificate, unless the owner said for this one release that such atoms go
  online too (`unproved`);
- each group without a yes: the entries of one family, the techniques, the site itself, the plan, and /next.
Everything else comes from the target. No reader sees it by itself: the tools that a text shows, certificates, notes for agents.
What points to a text or an atom that is not there is left out.
"""
import hashlib
import json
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


# ---- what comes besides texts, in groups ----

FAMILY = re.compile(r"library/(?:atoms/([\w-]+)/|clusters/([\w-]+)\.json$)")
SITE = {"site:web": ("The look and the tools of the site", ("web/",)),
        "site:plan": ("The plan of what is written and what is to come", ("docs/proposals/levels/units/", "docs/proposals/levels/arcs.yaml", "docs/proposals/levels/order.yaml")),
        "site:next": ("The questions, steps and paths of /next", ("library/placement/", "library/paths/"))}
TOOLS = ("web/components/study/", "web/public/")  # what is new here is seen only where a text shows it, so it comes with the text
REGISTER = "web/components/study/objects.tsx"  # the list of those tools
WORDS = ("title", "gist", "body", "hypotheses", "details", "steps", "parts")  # what a reader sees of an entry


def group_of(path, online):
    """The group to which a file belongs that is no text, or None if no reader sees it by itself. `online`: the paths there."""
    if path.startswith(("library/techniques/", "web/app/techniques/")):
        return "entries:techniques"
    if found := FAMILY.match(path):
        return f"entries:{found[1] or found[2]}"
    if path.startswith(STORIES) or path == REGISTER or (path.startswith(TOOLS) and path not in online):
        return None
    return next((name for name, (_, places) in SITE.items() if path.startswith(places)), None)


IMPORT = re.compile(r"""(?:\bfrom|\bimport\(?)\s*["'](\.{1,2}/[^"']+)["']""")


def carried(before, files):
    """The new files that new tools are made of, also outside the folder of the tools: no reader sees them but in the tools."""
    todo = [p for p in files if p.startswith(TOOLS[0]) and (p == REGISTER or p not in before) and files[p] != before.get(p)]
    out = set()
    while todo:
        path = todo.pop()
        if not path.endswith((".ts", ".tsx", ".js", ".mjs")):
            continue
        for name in IMPORT.findall(astra.blob(files[path][1])):
            stem = os.path.normpath(os.path.join(os.path.dirname(path), name))
            for one in (stem + end for end in ("", ".ts", ".tsx", ".js", "/index.ts", "/index.tsx")):
                if one in files and one not in before and one not in out:
                    out.add(one)
                    todo.append(one)
    return out


def merged(one="origin/claude/inquiry-uniform-fibres", other="origin/main"):
    """The working branch with main, as a tree: what is merged of the site. Where both changed the same lines, main counts."""
    done = subprocess.run(["git", "-C", str(astra.ROOT), "merge-tree", "--write-tree", "-X", "theirs", one, other], capture_output=True, text=True, check=False)
    if done.returncode:
        raise SystemExit(f"release: {one} and {other} do not merge by themselves. Merge main into the working branch first.\n{done.stdout[-1500:]}{done.stderr}")
    return done.stdout.split()[0]


def grouped(before, files, site, without=()):
    """{group: {path: (mode, object) or None}} of all that differs from what is online. The site and /next come from `site`,
    which holds only what is merged; the entries come from `files`. `without`: paths that stay as they are."""
    out, without = {}, {*without, *carried(before, files)}
    for path in sorted({*before, *files, *site}):
        group = group_of(path, before)
        now = (files if group and group.startswith("entries:") and not path.startswith("web/") else site).get(path)
        if group and path not in without and now != before.get(path):
            out.setdefault(group, {})[path] = now
    # An inventory alone is a count that no reader sees.
    return {g: found for g, found in out.items() if any(not p.startswith("library/clusters/") for p in found)}


def mark(found):
    """The mark of a group: it changes with each of its files."""
    return hashlib.sha256("".join(f"{p} {now[1] if now else '-'}\n" for p, now in sorted(found.items())).encode()).hexdigest()[:10]


def groups(old, new, site=None, unproved=False):
    """What a release could bring besides texts, for the desk: one dict for each group. An entry that claims something and
    has no certificate is left out and counted under `held`. `small`: changed, but in nothing that a reader reads, such as the
    name of a technique in a proof. `states`: a statement or definition that is online now reads differently."""
    lost, before = set() if unproved else set(held_atoms(old, new)), listing(old.sha)
    paths = {new.atoms[n] for n in lost}
    held = {}
    for path in paths:
        held[group_of(path, before)] = held.get(group_of(path, before), 0) + 1
    files, own = listing(new.sha), listing(site or merged())
    names = json.loads(astra.blob(own["web/data/subjects.json"][1]))
    subjects = {s["key"]: s["title"] for s in names["subjects"]}
    loader, out = getattr(yaml, "CSafeLoader", yaml.SafeLoader), []
    for name, found in grouped(before, files, own, paths).items():
        entries = []
        for path in (p for p in found if p.startswith("library/atoms/") and p.endswith(".yaml") and found[p]):
            was, now = (yaml.load(astra.blob(x[1]), loader) if x else None for x in (before.get(path), found[path]))
            small = bool(was) and all(was.get(k) == now.get(k) for k in WORDS)
            entries.append({"name": Path(path).stem, "title": now.get("title") or now.get("gist") or Path(path).stem, "new": not was, "small": small,
                            "states": bool(was) and not small and now.get("kind") in ("statement", "definition")})
        family = name.partition(":")[2]
        library = name.startswith("entries:")
        inventory = files.get(f"library/clusters/{family}.json") or before.get(f"library/clusters/{family}.json")
        key = json.loads(astra.blob(inventory[1]))["id"].split(".")[0] if library and inventory else family
        out.append({
            "id": name, "mark": mark(found), "route": "automatic",
            "subject": subjects.get(names["under"].get(key, key), "Other families") if library else None,
            "title": SITE[name][0] if not library else "Techniques, their overview and the practice" if family == "techniques" else names["families"].get(family) or family.replace("-", " ").capitalize(),
            "why": ("Entries of the library. Some of their claims have no certificate yet." if unproved else "Entries of the library. Each claim that is new or changed has its certificate.") if library else "It belongs to the site itself, not to one text.",
            "new": sum(e["new"] for e in entries) if library else sum(p not in before for p in found),
            "changed": sum(not e["new"] for e in entries) if library else sum(p in before for p in found),
            "small": sum(e["small"] for e in entries), "states": sum(e["states"] for e in entries), "held": held.get(name, 0),
            "entries": sorted(entries, key=lambda e: (not e["states"], not e["new"], e["small"], e["name"])), "files": len(found)})
    return out


def compose(old, new, yes, site=None, unproved=False):
    """(files, held texts, held atoms, faults). `yes` maps a text or a group to the mark that was approved. `site` is the tree
    that the site itself is taken from; None takes it from `new`. `unproved`: atoms without a certificate come along."""
    before, files = listing(old.sha), listing(new.sha)
    was, now = ({u: t.fingerprint(u) for u in t.units()} for t in (old, new))
    changed = {u for u in {*was, *now} if was.get(u) != now.get(u)}
    atoms = [] if unproved else held_atoms(old, new)
    lost = {new.atoms[n] for n in atoms}
    found = grouped(before, files, listing(site) if site else files, lost)
    marks = {**now, **{g: mark(what) for g, what in found.items()}}
    faults = [f"{u}: the yes was for {told}, the target has {marks.get(u, 'nothing')[:len(told)]}" for u, told in yes.items()
              if not marks.get(u, "").startswith(told)]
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
    back([p for n in atoms for p in {new.atoms[n], old.atoms.get(n, new.atoms[n])}])
    for group, what in found.items():
        if group not in yes:
            back(what)
        else:
            for path, blob in what.items():
                files.pop(path, None)
                if blob:
                    files[path] = blob
    # What an open pull request changes in the site is not merged, so nobody could say yes to it.
    tools = carried(before, listing(new.sha))
    back([p for p in {*before, *files} if (g := group_of(p, before)) and p not in {*lost, *tools} and p not in found.get(g, {})])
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


def placed(files, read, live, seen):
    """{path: new text} of the plan, in which each reading that only the site has keeps the place that it has online. `read` reads a
    file of the target, `seen` one that is online and listed in `live`."""
    data = lambda read, path: yaml.safe_load(read(path))  # noqa: E731
    ours, theirs = ({p: data(r, p) for p in f if p.startswith((UNITS, DESIGNS)) and p.endswith(".yaml")} for f, r in ((files, read), (live, seen)))

    def inquiries(plan):
        """{inquiry: (the file that says its readings, the inquiry there, its treatise)}"""
        out = {q["id"]: (p, q, t["id"]) for p, u in plan.items() if p.startswith(UNITS) for t in u["treatises"] for q in t["inquiries"]}
        return {i: (f"{DESIGNS}{i}.yaml", plan[f"{DESIGNS}{i}.yaml"], t) if f"{DESIGNS}{i}.yaml" in plan else (p, q, t) for i, (p, q, t) in out.items()}

    here, touched = inquiries(ours), set()
    known = {r["exists"] for _, q, _ in here.values() for r in q.get("readings") or [] if r.get("exists")}
    for i, (path, q, treatise) in inquiries(theirs).items():
        for r in q.get("readings") or []:
            if not r.get("exists") or r["exists"] in known or f"{DEVELOPMENTS}{r['exists']}.md" not in files:
                continue
            told = {k: r[k] for k in OUTLINE if k in r}
            if i not in here:
                homes = [(p, t) for p, u in ours.items() if p.startswith(UNITS) for t in u["treatises"] if t["id"] == treatise]
                if not homes:
                    continue
                new = {"id": i, "question": q["question"], "readings": []}
                homes[0][1]["inquiries"].append(new)
                here[i] = (homes[0][0], new, treatise)
            at, one, _ = here[i]
            same = [x for x in one.get("readings") or [] if x["id"] == r["id"]]
            if same:
                same[0]["exists"] = r["exists"]
            else:
                one["readings"] = [*(one.get("readings") or []), told]
            touched.add(at)
    return {path: dump(ours[path]) for path in touched}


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


LINK = re.compile(r"\]\(/read/[\w.-]+(?:#[\w-]*)?\)")
TREATISE = re.compile(r"\]\(/treatise/([\w-]+)(?:#[\w-]*)?\)")


def wants(made, target, yes):
    """(what stops the release, readings and treatises that are to come). The first: approved texts that show or link to something which the
    target has and the release does not. A technique is no hindrance: the site gives its name without a link while its page is
    not there. Neither is a plain link to a reading or a treatise, whose words the site then shows with "(to come)"."""
    atoms, readings = {n for n in target.atoms.keys() - made.atoms.keys() if not n.startswith("tech.")}, target.beside.keys() - made.beside.keys()
    families = {u[7:] for u in {*target.units()} - {*made.units()} if u.startswith("family:")}
    treatises = {u.split(":")[1] for u in {*target.units()} - {*made.units()} if u.startswith("treatise:")}
    names = re.compile(r"[\w-]+(?:\.[\w-]+)+")
    out, later = [], {}
    for unit in sorted(yes):
        text = "\n".join(made.read(p) for p in made.parts(unit) if not p.endswith(".svg"))
        words = set(names.findall(LINK.sub("]", text)))
        for name in {n for link in LINK.findall(text) for n in names.findall(link)} & readings - words:
            later.setdefault(name, []).append(unit)
        for name in {*TREATISE.findall(text)} & treatises:
            later.setdefault(f"treatise {name}", []).append(unit)
        missing = sorted(words & (atoms | readings)) + sorted(families & set(re.findall(r"\bfamily: *([\w-]+)", text)))
        if missing:
            homes = sorted({group_of(target.atoms[n], ()) for n in missing if n in atoms})
            out.append(f"{unit}: {', '.join(missing)}" + (f" (in {', '.join(homes)})" if homes else ""))
    return out, later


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


FRAME = ("web/lib/render.ts", "web/lib/developments.ts", "web/components/Reading.tsx", "web/app/study.css", "web/app/hands.css")


def frame(files, site, yes):
    """The approved texts that need the newest form of a page, if the site that shows it is held back."""
    if "site:web" in yes or all(files.get(p) == site.get(p) for p in FRAME):
        return []
    return sorted(u for u in yes if u.startswith(("reading:", "page:", "guide:", "treatise:")))


WRITTEN = re.compile(r"library/(?:atoms|developments|drills|treatises|arcs|subjects|atlas|pages|guides|inquiries|evidence)/(?!README\.md)")
IMPORTS = re.compile(r"lean/Arche/(?:\w+|Lessons/Index/\w+)\.lean")


def stood(ref, base):
    """{path: the objects that this file has been on the way from `base` to `ref`}, merges included."""
    out = {}
    for line in astra.git("log", "-m", "--raw", "--no-abbrev", "--no-renames", "--format=", f"{base}..{ref}").splitlines():
        about, path = line.split("\t", 1)
        out.setdefault(path, set()).update(about.split()[2:4])
    return out


def own_words(ours, base, live):
    """Whether our entry says something that neither the common ancestor nor the site says."""
    a, b, c = (yaml.safe_load(text) or {} for text in (ours, base, live))
    return any(a.get(k) != b.get(k) and a.get(k) != c.get(k) for k in {*a, *b})


def joined(ours, live, base, here=None, there=None, chosen=()):
    """({path: (mode, object)}, notes) of a target that loses nothing that is online: the working branch, file by file, with what
    only the site has. Texts, tools and certificates go online from open pull requests too, so the working branch lacks some of
    them, and a release made from it alone would take them away. `ours`, `live` and `base` are listings; `base` is where the two
    parted. `here` and `there` say what each file has been on the working branch and online since then (`stood`).

    A file that only one side changed is taken from that side. Where both did, and what is online once stood on the working
    branch, the working branch went on from it and counts, and the other way round. What is left was changed apart:
    - a text stays as it is online, a reading with its folder and its exercises: it was read and released in that form, and a
      certificate that is online belongs to exactly those words. `look` names the entries where ours has words of its own;
    - a list of Lean imports keeps every line;
    - all else, such as the site, the plan and the counts, comes from the working branch. A release cuts it to what is online. `site`
      names the files of the site among them, whose changes online are lost unless somebody brings them over.
    `chosen` are paths that somebody compared by hand and takes from the working branch."""
    here, there = here or {}, there or {}
    out, notes = dict(ours), {"kept": [], "newer": [], "both": [], "online": [], "look": [], "site": [], "gone": []}
    whole, atoms = set(), {Path(p).stem for p in {*ours, *live} if p.startswith("library/atoms/")}
    unknown = lambda blob: {n for n in re.findall(r"\[\[([\w.-]+)", astra.blob(blob))} - atoms  # noqa: E731
    for path, one in live.items():
        if path not in ours:
            if path in base:
                notes["gone"].append(path)
            else:
                out[path] = one
                notes["kept"].append(path)
        elif ours[path] == one or one == base.get(path) or path in chosen:
            continue
        elif path.startswith("library/atoms/") and unknown(one[1]) - unknown(ours[path][1]):
            notes["both"].append(path)  # what is online links to an entry that is nowhere, ours does not
        elif ours[path] == base.get(path):
            out[path] = one
            notes["newer"].append(path)
        elif one[1] in here.get(path, ()):
            notes["both"].append(path)
        elif ours[path][1] in there.get(path, ()) and not WRITTEN.match(path):
            out[path] = one
            notes["newer"].append(path)
            if path.startswith("web/"):
                notes["site"].append(path)  # it went on, or a release cut it to what was online
        elif WRITTEN.match(path):
            out[path] = one
            notes["online"].append(path)
            if path.startswith("library/atoms/") and ours[path][1] not in there.get(path, ()):
                if own_words(*(astra.blob(o[1]) if o else "" for o in (ours[path], base.get(path), one))):
                    notes["look"].append(path)
            if path.startswith("library/developments/"):
                whole.add(path.split("/")[2].removesuffix(".md"))
        elif IMPORTS.fullmatch(path):
            text = astra.blob(ours[path][1])
            more = [line for line in astra.blob(one[1]).splitlines(keepends=True) if line.startswith("import ") and line not in text]
            out[path] = (one[0], "".join(more) + text) if more else ours[path]
            notes["both"].append(path)
        else:
            notes["both"].append(path)
            if path.startswith("web/") and path != REGISTER:
                notes["site"].append(path)
    for name in whole:
        own = re.compile(rf"library/(?:developments/{re.escape(name)}(?:\.md$|/)|drills/{re.escape(name)}(?:\.yaml$|/))")
        out = {**{p: x for p, x in out.items() if not own.match(p)}, **{p: x for p, x in live.items() if own.match(p)}}
    for path in [p for p in out if re.fullmatch(r"library/\w+/certificates/[\w-]+\.json", p)]:  # the certificates of a text belong to its version
        text = path.replace("/certificates/", "/").removesuffix(".json") + ".md"
        side = live if out.get(text) == live.get(text) else ours
        if text in out and path in side and ours.get(text) != live.get(text):
            out[path] = side[path]
    text_of = lambda files: lambda p: files[p][1] if "\n" in files[p][1] else astra.blob(files[p][1])  # noqa: E731
    for path, text in placed(out, text_of(out), live, text_of(live)).items():
        out[path] = (out[path][0], text)
    register = {name: astra.blob(files[REGISTER][1]) for name, files in (("ours", ours), ("live", live)) if REGISTER in files}
    if len(register) == 2:
        text = register_of_both(register["ours"], register["live"])
        if text != register["ours"]:
            out[REGISTER] = (ours[REGISTER][0], text)  # a new text, which `commit` writes
    return out, notes


def register_of_both(ours, live):
    """The list of the things that compute, with those that only the site has. The desk joins it in the same way."""
    entries = lambda text: {m[1]: m[0] for m in re.finditer(r"^  \"?([\w-]+)\"?: \{\n[\s\S]*?^  \},\n", text, re.M)}  # noqa: E731
    here = entries(ours)
    lost = [text for name, text in entries(live).items() if name not in here]
    words = {w for text in lost for w in re.findall(r"\w+", text)}
    has = set(re.findall(r"\w+", " ".join(re.findall(r"^import (.*?) from ", ours, re.M))))
    lines = []
    for names, source in re.findall(r"^import \{ (.*) \} from (.*;\n)", live, re.M):
        if more := [n for n in names.split(", ") if n.split()[-1] in words - has]:
            lines.append(f"import {{ {', '.join(more)} }} from {source}")
    if not lost:
        return ours
    text = re.sub(r"^import ", lambda m: "".join(lines) + m[0], ours, count=1, flags=re.M)
    return re.sub(r"^\};$", lambda m: "".join(lost) + m[0], text, count=1, flags=re.M)


def lost_files(files, before):
    """Files of the site that are online and that the release would take away, but for the tools (`lost_tools`)."""
    return sorted(p for p in before if p.startswith(("web/app/", "web/components/", "web/lib/", "web/public/")) and p not in files and p not in lost_tools(files, before))


def lost_tools(files, before):
    """Tools of the site that are online and that the release would take away. No reader's text may lose what it shows."""
    return sorted(p for p in before if p.startswith("web/components/study/hands/") and p not in files)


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
