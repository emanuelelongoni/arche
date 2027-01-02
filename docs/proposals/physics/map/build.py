"""Compare physics degrees with the plan in ../../levels, and say which inquiries can be begun.

Run from the root: python3 docs/proposals/physics/map/build.py --write
topics.txt is counted by the script of docs/proposals/coverage. nature.txt holds one line for each inquiry of the tree,
labs.txt one line for each virtual lab.
"""
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("coverage", HERE.parents[1] / "coverage/build.py")
coverage = importlib.util.module_from_spec(spec)
spec.loader.exec_module(coverage)
coverage.HERE = HERE
TREE = "physics"


def lines():
    """nature.txt as {inquiry: (year, assumes, do, needs)}."""
    out = {}
    for line in (HERE / "nature.txt").read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            name, year, assumes, do, needs = [c.strip() for c in line.split("|")]
            out[name] = (int(year), assumes, do, needs.split())
    return out


def labs():
    """labs.txt as {inquiry: [name, question, faults, plan, data]}."""
    out = {}
    for line in (HERE / "labs.txt").read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            name, inquiry, *rest = [c.strip() for c in line.split("|")]
            out[inquiry] = [name, *rest]
    return out


def far(q):
    """How far an inquiry has come."""
    read = [bool(r.get("exists")) for r in q.get("readings") or []]
    if read and all(read):
        return "written"
    return "part written" if any(read) else "designed" if q.get("designed") else "outline"


def check(nature, plan, mine, bench):
    faults = [f"{q}: in the tree and not in nature.txt" for q in mine if q not in nature]
    faults += [f"{q}: in nature.txt and not in the tree" for q in nature if q not in mine]
    faults += [f"{q}: waits for {n}, which is no inquiry" for q in nature for n in nature[q][3] if n not in plan]
    faults += [f"{b[0]}: a lab for {q}, which is not in the tree" for q, b in bench.items() if q not in mine]
    done, left = set(), {q: {n for n in v[3] if n in nature} for q, v in nature.items()}
    while ready := [q for q in left if left[q] <= done]:
        done |= set(ready)
        left = {q: n for q, n in left.items() if q not in done}
    faults += [f"{q}: waits for itself in a circle" for q in left]
    faults += [f"{q}: year {nature[q][0]}, but waits for {n} of year {nature[n][0]}"
               for q in nature for n in nature[q][3] if n in nature and nature[n][0] > nature[q][0]]
    return faults


def waits(q, nature, plan):
    """The inquiries that are not even begun and that q waits for."""
    return [n for n in nature[q][3] if far(plan[n]) == "outline"]


def text(tree, nature, plan, bench):
    out = ["", "# Inquiry by inquiry", "",
           "Year 4 is the Master's year. *Waits for* names the inquiries that are used and are only an outline so far.", ""]
    for s in tree["treatises"]:
        out += [f"## {s['title']}", "", s["about"], "",
                "| Inquiry | Year | Question | Readings | State | What is assumed about nature | What one can do or look up | Virtual lab | Waits for |",
                "|---|---:|---|---:|---|---|---|---|---|"]
        for q in s["inquiries"]:
            q = plan[q["id"]]
            year, assumes, do, _ = nature[q["id"]]
            out.append(f"| `{q['id']}` | {year} | {q['question']} | {len(q['readings'])} | {far(q)} | {assumes} | {do} | "
                       f"{bench[q['id']][0] if q['id'] in bench else '–'} | "
                       f"{', '.join(f'`{n}`' for n in waits(q['id'], nature, plan)) or '–'} |")
        out.append("")
    out += ["## The virtual labs", "", "The reader is not told the faults. What a lab is, and what it is not, stands in [README.md](README.md#the-laboratory).", "",
            "| Lab | Inquiry | Year | The question | Hidden faults | The plan that finds them | Real data at the end |", "|---|---|---:|---|---|---|---|"]
    for q in sorted(bench, key=lambda q: (nature[q][0], bench[q][0])):
        name, question, faults, way, data = bench[q]
        out.append(f"| {name} | `{q}` | {nature[q][0]} | {question} | {faults} | {way} | {data} |")
    out.append("")
    free = [q for q in nature if far(plan[q]) != "written" and not waits(q, nature, plan)]
    out += ["## What can be begun now", "",
            "Everything these inquiries use is written, or at least designed. Made from the plan, so the list grows by itself.", ""]
    out += [f"- Year {y}: " + (", ".join(f"`{q}`" for q in free if nature[q][0] == y) or "none") for y in range(1, 5)]
    n = [sum(v[0] == y for v in nature.values()) for y in range(1, 5)]
    out += ["", f"Inquiries by year: {n[0]}, {n[1]}, {n[2]}, and {n[3]} of the Master's. "
            f"Readings: {sum(len(plan[q]['readings']) for q in nature)}, of which "
            f"{sum(bool(r.get('exists')) for q in nature for r in plan[q]['readings'])} are written."]
    asked = {}
    for q in nature:
        for m in waits(q, nature, plan):
            if m not in nature:
                asked.setdefault(m, []).append(q)
    out += ["", "## Which mathematics holds up most", "", "Inquiries of mathematics that are only an outline, with what waits for them.", "",
            "| Mathematics | Holds up |", "|---|---|"]
    out += [f"| `{m}` | {', '.join(f'`{q}`' for q in qs)} |" for m, qs in sorted(asked.items(), key=lambda x: (-len(x[1]), x[0]))]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    trees, _ = coverage.levels.load(traced=False)
    plan = {q["id"]: q for t in trees for s in t["treatises"] for q in s["inquiries"]}
    tree = next(t for t in trees if t["id"] == TREE)
    table, nature, bench = coverage.rows(), lines(), labs()
    faults = coverage.fill(table, plan, coverage.library())
    faults += check(nature, plan, [q["id"] for s in tree["treatises"] for q in s["inquiries"]], bench)
    named = {q for r in table for q in r["inquiries"]}
    faults += [f"{q}: no topic of a degree names it" for q in nature if q not in named]
    if faults:
        sys.exit("\n".join(faults))
    page = coverage.text(table).replace("../levels.", "../../levels, and nature.txt.") + text(tree, nature, plan, bench)
    if "--write" in sys.argv:
        (HERE / "table.md").write_text(page, encoding="utf-8")
    print(page[page.index("## Counts"):page.index("# Inquiry by inquiry")] + page[page.index("## What can be begun"):])
