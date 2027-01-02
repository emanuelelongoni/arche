#!/usr/bin/env python3
"""Check the hard problems and the ends of paths in library/problems. The format is in library/problems/README.md.

    python3 tools/problems.py

It checks the form and that everything named exists. It does not read the mathematics.
"""
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
HARD = {"follows", "size", "lab", "helps", "found", "next", "origin"}
SIZES = {"minutes", "evening", "days"}
NAME = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*")


def readings(names, root):
    return [f"no reading {n}" for n in names if not (root / f"library/developments/{n}.md").is_file()]


def texts(where, entry, keys):
    return [f"{where}: {k} is missing" for k in keys if not (isinstance(entry.get(k), str) and entry[k].strip())]


def hard(path, root=ROOT):
    """The faults of one hard problem, as sentences."""
    h = yaml.safe_load(path.read_text(encoding="utf-8"))
    bad = [f"unknown key {k}" for k in set(h) - HARD] + texts("the problem", h, ("found", "origin"))
    for name in (path.stem, f"{path.stem}.solution"):
        if not any((root / "library/atoms").glob(f"*/{name}.yaml")):
            bad.append(f"no atom {name}")
    bad += readings(h.get("follows") or [], root) if h.get("follows") else ["follows no reading"]
    if h.get("size") not in SIZES:
        bad.append(f"size is one of {', '.join(sorted(SIZES))}")
    if len(h.get("helps") or []) != 3:
        bad.append("has not three helps")
    if h.get("lab") and not (root / f"web/components/study/hands/{h['lab']}.tsx").is_file():
        bad.append(f"no tool {h['lab']}")
    return bad + texts("next", h.get("next") or {}, ("ask", "answer"))


def end_of_path(path, root=ROOT):
    """The faults of the end of one path, as sentences."""
    p = yaml.safe_load(path.read_text(encoding="utf-8"))
    bad = [] if (root / f"docs/proposals/levels/designs/{path.stem}.yaml").is_file() else ["no inquiry has this name"]
    paper = p["paper"]
    for part, keys, back in ((p["moves"], ("ask", "move"), "from"), (p["review"], ("title", "ask", "answer"), "back"), (paper["first"] + paper["second"], ("ask", "answer"), "back")):
        ids = [q.get("id") or "" for q in part]
        bad += [f"{i!r} is no name, or stands twice" for i in ids if not NAME.fullmatch(i) or ids.count(i) > 1]
        for q in part:
            bad += texts(q.get("id"), q, keys) + readings(q.get(back) or [], root)
    bad += [f"{c} is no hard problem" for c in p["challenge"] if not (root / f"library/problems/{c}.yaml").is_file()]
    if not 0 < paper["choose"] <= len(paper["second"]) or not 30 <= paper["minutes"] <= 180:
        bad.append("a paper has 30 to 180 minutes, and as many questions in part two as one has to choose")
    return bad


def faults(root=ROOT):
    here = root / "library/problems"
    return [f"{p.relative_to(root)}: {b}" for check, files in ((hard, here.glob("*.yaml")), (end_of_path, here.glob("paths/*.yaml"))) for p in sorted(files) for b in check(p, root)]


if __name__ == "__main__":
    found = faults()
    print("\n".join(found) or "the hard problems and the ends of paths are in form")
    sys.exit(bool(found))
