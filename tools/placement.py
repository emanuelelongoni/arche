#!/usr/bin/env python3
"""Check the questions of the placement, library/placement/*.yaml. The form is in the README there.

    python3 tools/placement.py            # errors, and the readings with fewer than two questions
"""
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
LOAD = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
ASKABLE = {"choice", "table", "number"}
# Words of a question that speak of its own page.
LEANS = re.compile(r"\b(above|earlier|in this section|this proof|the (first|second) proof|as stated|opening example)\b", re.I)
SPEAKS_OF = {"permutations": re.compile(r"\\,\s*\d.*?\)|\b[SA]_\{?\d"), "determinants": re.compile(r"GL_")}


def load(path):
    return yaml.load(path.read_text(encoding="utf-8"), LOAD)


def plan(root):
    """Every designed reading as `inquiry/reading`, with the readings it needs and the page that is written."""
    out = {}
    for f in sorted((root / "docs/proposals/levels/designs").glob("*.yaml")):
        for r in load(f)["readings"]:
            needs = [n if "/" in n else f"{f.stem}/{n}" for n in r.get("needs") or {}]
            out[f"{f.stem}/{r['id']}"] = {"needs": needs, "exists": r.get("exists")}
    return out


def drills(root):
    out = {}
    for f in sorted((root / "library/drills").glob("*.yaml")):
        for pile in load(f).get("piles", []) if f.stem != "background" else []:
            out.update({i["id"]: i for i in pile["items"] if "id" in i})
    return out


def check(root=ROOT):
    """The errors, and the readings that have only one question."""
    errors, thin = [], []
    readings, known = plan(root), drills(root)
    background = set(load(root / "library/drills/background.yaml"))
    for f in sorted((root / "library/placement").glob("*.yaml")):
        asked = load(f)["readings"]
        seen = {}
        for r, questions in asked.items():
            if r not in readings:
                errors.append(f"{r}: the plan has no such reading")
                continue
            for n in readings[r]["needs"]:
                if n not in asked:
                    errors.append(f"{r}: needs {n}, which has no questions")
            if len(questions) < 2:
                thin.append(r)
            for q in questions:
                kind = [k for k in ("drill", "check") if k in q]
                if len(kind) != 1 or set(q) - {"drill", "check", "say", "needs"}:
                    errors.append(f"{r}: an entry has a drill or a check, and at most say and needs")
                    continue
                name = q[kind[0]]
                if name in seen:
                    errors.append(f"{r}: {name} is asked for {seen[name]} too")
                seen[name] = r
                if kind == ["drill"]:
                    c = known.get(name)
                    needs = set(c["marks"]["needs"]) if c else set()
                    if c and c["form"] == "make":
                        errors.append(f"{r}: {name} has no single right answer to keep")
                else:
                    page, _, number = name.rpartition(".")
                    path = root / f"library/developments/{page}/checks/{number}.yaml"
                    c = load(path) if path.is_file() else None
                    needs = set(q.get("needs", []))
                    if c and c["form"] not in ASKABLE:
                        errors.append(f"{r}: {name} is a {c['form']}, which the placement cannot ask")
                    if page != readings[r]["exists"]:
                        errors.append(f"{r}: {name} belongs to another reading")
                if not c:
                    errors.append(f"{r}: no {kind[0]} {name}")
                    continue
                if (c.get("lean") or {}).get("status") != "certified":
                    errors.append(f"{r}: the key of {name} is not certified")
                for b in needs - background:
                    errors.append(f"{r}: {b} is not in background.yaml")
                words = c["question"] + str(c.get("options", "")) + str(c.get(c["form"], ""))
                if LEANS.search(c["question"]) and "say" not in q:
                    errors.append(f"{r}: the question of {name} leans on its page")
                for b, sign in SPEAKS_OF.items():
                    if sign.search(words) and b not in needs:
                        errors.append(f"{r}: {name} speaks of {b}, which is not among its needs")
                if q.get("say", "").count("$") % 2:
                    errors.append(f"{r}: odd number of dollar signs before {name}")
    return errors, thin


def main():
    errors, thin = check()
    for e in errors:
        print("error:", e)
    if thin:
        print("one question only:", ", ".join(thin))
    if errors:
        raise SystemExit(f"{len(errors)} errors")
    print("The questions of the placement are in order.")


if __name__ == "__main__":
    sys.exit(main())
