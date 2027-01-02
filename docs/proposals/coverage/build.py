"""Compare topics.txt with the plan in ../levels. Run from the root: python3 docs/proposals/coverage/build.py --write"""
import fnmatch
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tools"))
import levels  # noqa: E402


def library():
    """Ids of the statements and definitions. grep reads the 34,000 files in a second."""
    found = subprocess.run(["grep", "-rlE", "^kind: (statement|definition)$", str(ROOT / "library/atoms")],
                           capture_output=True, text=True, check=True).stdout
    return sorted(os.path.basename(f)[:-5] for f in found.splitlines())


def rows():
    part, out = "", []
    for line in (HERE / "topics.txt").read_text().splitlines():
        if line.startswith("="):
            part = line[1:].strip()
        elif line and not line.startswith("#"):
            topic, stage, where, inquiries, atoms, lacks = [c.strip() for c in line.split("|")]
            split = lambda s, by: [x.strip() for x in s.split(by) if x.strip() not in ("", "-")]
            out.append(dict(part=part, topic=topic, stage=stage, where=where, inquiries=split(inquiries, ","),
                            atoms=split(atoms, " "), lacks=lacks))
    return out


def fill(table, plan, ids):
    faults = []
    for r in table:
        hit = {i for p in r["atoms"] for i in fnmatch.filter(ids, p)}
        for p in r["atoms"]:
            if not fnmatch.filter(ids, p):
                faults.append(f"{r['topic']}: no atom matches {p}")
        for q in r["inquiries"]:
            if q not in plan:
                faults.append(f"{r['topic']}: no inquiry {q}")
        qs = [plan[q] for q in r["inquiries"] if q in plan]
        r["n"] = len(hit)
        r["designed"] = [q["id"] for q in qs if q.get("designed")]
        r["outline"] = [q["id"] for q in qs if not q.get("designed")]
        read = [x for q in qs for x in q.get("readings") or []]
        r["written"], r["readings"] = sum(bool(x.get("exists")) for x in read), len(read)
        r["state"] = ("nothing" if not r["n"] and not qs else "atoms without a place" if not qs else
                      "outline without atoms" if not r["n"] else
                      "outline" if not r["designed"] and not r["written"] else
                      "written" if r["readings"] and r["written"] == r["readings"] else "in part")
    return faults


def text(table):
    out = ["<!-- Made by build.py from topics.txt and ../levels. Do not edit. -->", "",
           "# Topic by topic", "", "How to read the columns is explained in [README.md](README.md).", ""]
    names = {"B": "BSc", "M": "MSc"}
    for part in dict.fromkeys(r["part"] for r in table):
        out += [f"## {part}", "", "| Topic | Stage | Taught in | Atoms | Designed | Outline only | Readings written | State | Missing as mathematics |",
                "|---|---|---|---:|---|---|---:|---|---|"]
        for r in (r for r in table if r["part"] == part):
            out.append("| {topic} | {s} | {where} | {n} | {d} | {o} | {written} of {readings} | {state} | {lacks} |".format(
                s=names[r["stage"]], d=", ".join(r["designed"]) or "–", o=", ".join(r["outline"]) or "–", **r))
        out.append("")
    count = Counter((r["stage"], r["state"]) for r in table)
    states = ["written", "in part", "outline", "outline without atoms", "atoms without a place", "nothing"]
    out += ["## Counts", "", "| Stage | Topics | " + " | ".join(states) + " |", "|---|" + "---:|" * 7]
    for s in "BM":
        out.append(f"| {names[s]} | {sum(count[s, x] for x in states)} | " + " | ".join(str(count[s, x]) for x in states) + " |")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    trees, _ = levels.load(traced=False)
    plan = {q["id"]: q for t in trees for s in t["treatises"] for q in s["inquiries"]}
    table = rows()
    faults = fill(table, plan, library())
    print("\n".join(faults) or "every pattern and every inquiry found")
    page = text(table)
    if "--write" in sys.argv:
        (HERE / "table.md").write_text(page)
    print(page[page.index("## Counts"):])
    sys.exit(bool(faults))
