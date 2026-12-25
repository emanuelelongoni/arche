#!/usr/bin/env python3
"""Checks the form of cases.yaml, harder.yaml and slips.yaml: the exercises exist, ids are unique, each fault is quoted from its answer."""
import pathlib, re, sys
from collections import Counter

import yaml

HERE = pathlib.Path(__file__).parent
ROOT = HERE.parents[2]


def exists(exercise: str) -> bool:
    if "/" not in exercise:
        return any((ROOT / "library/atoms").glob(f"*/{exercise}.yaml"))
    page, name = exercise.split("/")
    for folder in ("pages", "developments"):
        f = ROOT / "library" / folder / f"{page}.md"
        if f.exists() and re.search(rf"^:::write {re.escape(name)} ", f.read_text(), re.M):
            return True
    return False


def main() -> int:
    bad, seen, labels = [], set(), Counter()
    first = yaml.safe_load((HERE / "cases.yaml").read_text())
    cases = first + yaml.safe_load((HERE / "harder.yaml").read_text()) + yaml.safe_load((HERE / "slips.yaml").read_text())
    rubrics = {}
    for f in sorted((ROOT / "library/rubrics").glob("*.yaml")):
        rubrics.update(yaml.safe_load(f.read_text()))
    for exercise, r in rubrics.items():
        if not exists(exercise):
            bad.append(f"{exercise}: a rubric for no exercise")
        if set(r) != {"must", "may_use", "mistakes"} or not all(isinstance(x, str) for v in r.values() for x in v):
            bad.append(f"{exercise}: a rubric has must, may_use and mistakes, each a list of sentences")
    for c in cases:
        if not exists(c["exercise"]):
            bad.append(f"{c['exercise']}: no such exercise")
        # The harder answers are to exercises without a rubric, on purpose: most exercises have none.
        if (c["exercise"] in rubrics) != (c in first):
            bad.append(f"{c['exercise']}: cases.yaml needs a rubric, the others must have none")
        for a in c["answers"]:
            labels[a["label"]] += 1
            if a["id"] in seen:
                bad.append(f"{a['id']}: twice")
            seen.add(a["id"])
            fault = a.get("fault")
            for s in a.get("slips", []):
                if a["text"].count(s) != 1:
                    bad.append(f"{a['id']}: the slip “{s}” is not in the answer exactly once")
            if a["label"] not in ("sound", "gap", "error") or (a["label"] == "sound") != (fault is None):
                bad.append(f"{a['id']}: label and fault do not agree")
            if fault and ("quote" in fault) == ("missing" in fault):
                bad.append(f"{a['id']}: a fault has either a quote or what is missing")
            if fault and "quote" in fault and a["text"].count(fault["quote"]) != 1:
                bad.append(f"{a['id']}: the quote is not in the answer exactly once")
    print(f"{len(cases)} exercises, {len(seen)} answers: " + ", ".join(f"{n} {k}" for k, n in labels.items()))
    print("\n".join(bad) or "form in order")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
