#!/usr/bin/env python3
"""Check library/mistakes: the wrong answers that show a mistake, and the questions asked about it.

    python3 tools/mistakes.py

The format is described in library/mistakes/README.md. That an answer follows from the mistake is for a reader to judge.
"""
import pathlib
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
KEYS = {"id", "says", "signs", "ask", "earlier"}
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


def drills(folder):
    """Every fixed drill by its id."""
    found = {}
    for file in sorted(folder.glob("*.yaml")):
        for pile in (yaml.load(file.read_text(), LOADER) or {}).get("piles") or []:
            found.update({i["id"]: i for i in pile["items"] if "form" in i and "id" in i})
    return found


def sign_error(drill, sign):
    """What is wrong with a sign, or None."""
    form, answer = drill["form"], drill["answer"]
    if form == "yesno":
        return None if isinstance(sign, bool) and sign != answer else "the sign must be the wrong one of true and false"
    if form == "numbers":
        if not isinstance(sign, dict) or not sign or not all(type(k) is int and type(v) is int for k, v in sign.items()):
            return "the sign must name rows and numbers"
        right = answer if isinstance(answer, list) else [answer]
        bad = [k for k, v in sign.items() if not 0 <= k < len(right) or right[k] == v]
        return f"rows {bad} do not exist, or have the right number" if bad else None
    if form not in ("choice", "fault"):
        return f"a drill of the form {form} has no signs"
    right = set(answer if isinstance(answer, list) else [answer])
    exactly = isinstance(sign, dict)
    if exactly and set(sign) != {"exactly"}:
        return "the sign must be a list of options, or `exactly` with such a list"
    options = sign["exactly"] if exactly else sign
    count = len(drill.get("options") or drill.get("lines"))
    if not isinstance(options, list) or not options or not all(type(o) is int and 0 <= o < count for o in options):
        return "the sign must be a list of options that exist"
    if exactly:
        return "these are the right options" if set(options) == right else None
    return f"options {sorted(right & set(options))} are right" if right & set(options) else None


def errors(mistakes, known, readings):
    out, ids = [], set()
    for m in mistakes:
        name = m.get("id", "?")
        if set(m) - {"later"} != KEYS:
            out.append(f"{name}: has the keys {sorted(m)}, and needs {sorted(KEYS)}")
            continue
        if name in ids:
            out.append(f"{name}: named twice")
        ids.add(name)
        for drill, sign in m["signs"].items():
            wrong = sign_error(known[drill], sign) if drill in known else "no such drill"
            if wrong:
                out.append(f"{name}: {drill}: {wrong}")
        out += [f"{name}: asks {q}, which is not among its signs" for q in m["ask"] if q not in m["signs"]]
        if len(set(m["ask"])) < 2:
            out.append(f"{name}: needs two questions, or somebody who comes from one of them is asked it again")
        out += [f"{name}: no reading {r}" for r in m["earlier"] if r not in readings]
        out += [f"{name}: {q} is later, and is not asked" for q in m.get("later", []) if q not in m["ask"]]
        if not m["earlier"]:
            out.append(f"{name}: leads to no reading")
    return out


def main():
    known = drills(ROOT / "library/drills")
    readings = {f.stem for f in (ROOT / "library/developments").glob("*.md")}
    mistakes = [m for f in sorted((ROOT / "library/mistakes").glob("*.yaml")) for m in yaml.load(f.read_text(), LOADER)["mistakes"]]
    found = errors(mistakes, known, readings)
    print("\n".join(found) or f"{len(mistakes)} mistakes, shown by answers to {len({d for m in mistakes for d in m['signs']})} drills")
    return bool(found)


if __name__ == "__main__":
    sys.exit(main())
