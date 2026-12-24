#!/usr/bin/env python3
"""Check the assignments at the end of inquiries, in library/inquiries. Their format is in the README there.

    python3 tools/assignments.py

It checks the form and that everything named exists. It does not read the mathematics.
"""
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
MUST = {"id", "title", "question", "good"}
MAY = {"note", "why"}


def check(path, atoms, root=ROOT):
    """The faults of one file, as sentences."""
    entries = yaml.safe_load(path.read_text())
    if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
        return ["is not a list of entries"]
    bad = [] if 2 <= len(entries) <= 3 else [f"has {len(entries)} assignments, not two or three"]
    ids = [e.get("id") for e in entries]
    bad += [f"{i} is there twice" for i in {i for i in ids if ids.count(i) > 1}]
    for e in entries:
        name = e.get("id")
        if not re.fullmatch(r"[a-z0-9-]+", str(name)):
            bad.append(f"{name}: an id is made of small letters, digits and hyphens")
        bad += [f"{name}: lacks {k}" for k in sorted(MUST) if not e.get(k)]
        bad += [f"{name}: unknown key {k}" for k in sorted(set(e) - MUST - MAY)]
        if not isinstance(e.get("good"), list):
            bad.append(f"{name}: `good` is a list")
        for t in [e.get(k) or "" for k in ("title", "question", "note", "why")] + list(e.get("good") or []):
            if t.count("$") % 2:
                bad.append(f"{name}: odd number of dollar signs: {t[:60]}")
            bad += [f"{name}: no atom {a}" for a in re.findall(r"\]\(/atom/([\w.\-]+)\)", t) if a not in atoms]
            bad += [f"{name}: no figure {f}" for f in re.findall(r"!\[([\w-]+)\]", t)
                    if not (root / f"library/drills/figures/{f}.svg").is_file()]
    return bad


def main():
    atoms = {p.stem for p in (ROOT / "library/atoms").glob("*/*.yaml")}
    files = sorted((ROOT / "library/inquiries").glob("*.yaml"))
    faults = [f"{p.stem}: {f}" for p in files for f in check(p, atoms)]
    faults += [f"{p.stem}: the plan has no design of this name" for p in files
               if not (ROOT / f"docs/proposals/levels/designs/{p.stem}.yaml").is_file()]
    print("\n".join(faults) or f"{len(files)} inquiries with assignments, no fault")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
