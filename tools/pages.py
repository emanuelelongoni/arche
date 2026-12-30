#!/usr/bin/env python3
"""Check the pages of atoms in library/pages. The format is described in library/pages/README.md.

    python3 tools/pages.py

It checks the form, that everything named exists, and that each claim names a certificate that is there.
It does not read the mathematics.
"""
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
KINDS = {"same", "stronger", "weaker", "elsewhere", "confused", "next"}
FRONT = {"id", "status", "reading", "says", "needs", "techniques", "neighbours"}
ITEM = {"atom", "name", "says", "how", "more"}


def strings(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, (list, dict)):
        for y in x.values() if isinstance(x, dict) else x:
            yield from strings(y)


def check(path, atoms, root=ROOT):
    """The faults of one page, as sentences."""
    bad = []
    m = re.match(r"---\n(.*?)\n---\n(.*)\Z", path.read_text(), re.S)
    if not m:
        return ["has no front matter"]
    front, body = yaml.safe_load(m[1]), m[2]
    if front.get("id") != path.stem or path.stem not in atoms:
        bad.append("id is not the name of the file, or no atom")
    bad += [f"unknown key {k}" for k in set(front) - FRONT]
    if not front.get("needs"):
        bad.append("does not say what it needs")
    reading = front.get("reading") or []
    around = reading if isinstance(reading, list) else []
    readings = [r.get("id") for r in around] if around else [reading] if reading else []
    bad += [f"no reading {r}" for r in readings if not (root / f"library/developments/{r}.md").is_file()]
    bad += [f"the reading {r.get('id')} needs id and says" for r in around if set(r) != {"id", "says"}]
    if atoms.get(path.stem) == "definition" and not around:
        bad.append("is a definition: list under `reading` the readings built around it, and what each one answers")

    groups = front.get("neighbours") or {}
    bad += [f"no kind of neighbour is called {k}" for k in set(groups) - KINDS]
    entries = [("techniques", t) for t in front.get("techniques") or []]
    entries += [(k, i) for k, g in groups.items() for i in g.get("items") or []]
    for kind, e in entries:
        if not e.get("name") or not e.get("says") or set(e) - ITEM:
            bad.append(f"{kind}: an entry needs name and says, and knows only {', '.join(sorted(ITEM))}")
        if (kind == "elsewhere") != bool(e.get("how")):
            bad.append(f"{kind}: {e.get('name')}: `how` belongs to `elsewhere`, and always there")
        bad += [f"{kind}: no atom {e[k]}" for k in ("atom", "more") if k in e and e[k] not in atoms]

    for name, there in (("techniques", bool(front.get("techniques"))), ("neighbours", bool(groups))):
        if len(re.findall(rf"^::{name}\s*$", body, re.M)) != int(there):
            bad.append(f"::{name} must stand in the text once if the front matter has them, and not otherwise")

    drills = root / f"library/drills/{path.stem}.yaml"
    piles = [p["name"] for p in yaml.safe_load(drills.read_text())["piles"]] if drills.is_file() else []
    shown = re.findall(r"^::drills\s+(\S+)", body, re.M)
    if sorted(piles) != sorted(shown):
        bad.append(f"shows the piles {shown}, and its drills have {piles}")
    bad += [f"no problem {p}" for p in re.findall(r"^::problem\s+(\S+)", body, re.M) if p not in atoms]

    said = [*strings(front), body]
    for t in said:
        for a in re.findall(r"\[\[([\w.\-]+)(?:\|[^\]]+)?\]\]|\]\(/atom/([\w.\-]+)\)", t):
            if (a[0] or a[1]) not in atoms:
                bad.append(f"no atom {a[0] or a[1]}")
        for f in re.findall(r"!\[([\w-]+)\]", t):
            places = [root / "library/drills/figures", *(root / f"library/developments/{r}/figures" for r in readings)]
            if not any((d / f"{f}.svg").is_file() for d in places):
                bad.append(f"no figure {f}")
        if t.count("$") % 2:
            bad.append(f"odd number of dollar signs: {t[:60]}")
    if len(re.findall(r"^:::\w", body, re.M)) != len(re.findall(r"^:::\s*$", body, re.M)):
        bad.append("a block is not closed")

    maps = [root / "library/pages/figures", *(root / f"library/developments/{r}/figures" for r in readings)]
    bad += [f"no map of proofs {m}" for m in re.findall(r"^::proofs\s+(\S+)", body, re.M)
            if not any((d / f"{m}.yaml").is_file() for d in maps)]

    maths = path.with_name(f"{path.stem}.mathematics.yaml")
    claims = {c["id"]: c for c in yaml.safe_load(maths.read_text())} if maths.is_file() else {}
    bad += [f"the claim {c} is not in its mathematics" for c in re.findall(r"^:::claim\s+(\S+)", body, re.M) if c not in claims]
    for name, c in claims.items():
        lean = c.get("lean") or {}
        if c.get("claim") and c.get("place") and lean.get("status") == "open" and lean.get("scope"):
            continue  # waits for its certificate, as a drill may
        if not c.get("claim") or not c.get("place") or lean.get("status") != "certified" or not lean.get("scope"):
            bad.append(f"{name}: needs place, claim and a certificate with its scope")
            continue
        file = root / lean["path"]
        last = lean["declaration"].rsplit(".", 1)[-1]
        if not file.is_file() or not re.search(rf"^(?:theorem|lemma)\s+(?:\w+\.)*{re.escape(last)}\b", file.read_text(), re.M):
            bad.append(f"{name}: no theorem {last} in {lean['path']}")
    return bad


def main():
    atoms = {p.stem: re.search(r"^kind: (\S+)", p.read_text(), re.M)[1] for p in (ROOT / "library/atoms").glob("*/*.yaml")}
    pages = sorted(p for p in (ROOT / "library/pages").glob("*.md") if p.name != "README.md")
    faults = [f"{p.stem}: {f}" for p in pages for f in check(p, atoms)]
    faults += [f"{p.name}: has no page" for p in (ROOT / "library/pages").glob("*.yaml")
               if not p.with_name(re.sub(r"\.(?:mathematics|bench|again)\.yaml$", ".md", p.name)).is_file()]
    print("\n".join(faults) or f"{len(pages)} pages, no fault")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
