"""Check topics.txt and write table.md and the page map.html from it. Run from the root:

python3 docs/proposals/philosophy/map/build.py --write
"""
import fnmatch
import graphlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIELDS = ["id", "topic", "stage", "at", "needs", "question", "form", "entry", "modern", "open", "atoms"]
STAGES = {"1": "First year", "2": "Finals", "3": "Master's"}
FORMS = ("dispute", "reading", "tool")
FIRST_YEAR = re.compile(r"O-(General|Logic|TLP|Moral|MP|PP|CSP|Mods)|C-IA\d")


def rows():
    part, out = "", []
    for line in (HERE / "topics.txt").read_text(encoding="utf-8").splitlines():
        if line.startswith("="):
            part = line[1:].strip()
        elif line and not line.startswith("#"):
            cells = [c.strip() for c in line.split("|")]
            if len(cells) != len(FIELDS):
                raise SystemExit(f"{cells[0]}: {len(cells)} columns instead of {len(FIELDS)}")
            row = dict(zip(FIELDS, cells), part=part)
            for name in ("at", "needs", "modern", "open"):
                row[name] = [x.strip() for x in row[name].split(";") if x.strip()]
            row["atoms"] = [x for x in row["atoms"].split() if x != "-"]
            out.append(row)
    return out


def library():
    found = subprocess.run(["grep", "-rlE", "^kind: (statement|definition)$", str(ROOT / "library/atoms")],
                           capture_output=True, text=True, check=True).stdout
    return sorted(Path(f).stem for f in found.splitlines())


def check(table, ids):
    """Fill in what follows from the file, and return the faults."""
    by, faults = {r["id"]: r for r in table}, []
    if len(by) != len(table):
        faults.append("an id stands twice")
    for r in table:
        r["leads"] = [s["id"] for s in table if r["id"] in s["needs"]]
        if r["stage"] not in STAGES or r["form"] not in FORMS:
            faults.append(f"{r['id']}: stage or form")
        for n in r["needs"]:
            if n not in by:
                faults.append(f"{r['id']}: needs {n}, which is no topic")
            elif by[n]["stage"] > r["stage"]:
                faults.append(f"{r['id']}: needs {n}, which comes at a later stage")
        if r["stage"] == "1" and not any(map(FIRST_YEAR.search, r["at"])):
            faults.append(f"{r['id']}: first year, but no first-year course")
        for p in r["atoms"]:
            if not fnmatch.filter(ids, p):
                faults.append(f"{r['id']}: no atom matches {p}")
        r["n"] = len({i for p in r["atoms"] for i in fnmatch.filter(ids, p)})
    try:
        list(graphlib.TopologicalSorter({r["id"]: r["needs"] for r in table}).static_order())
    except graphlib.CycleError as e:
        faults.append(f"circle: {e.args[1]}")
    return faults


def text(table):
    by = {r["id"]: r for r in table}
    out = ["<!-- Made by build.py from topics.txt. Do not edit. -->", "", "# Topic by topic", "",
           "[README.md](README.md) explains the columns.", "",
           "| | " + " | ".join(STAGES.values()) + " | All | With an open primary text | With atoms here |", "|---|" + "---:|" * 6]
    parts = list(dict.fromkeys(r["part"] for r in table))
    for p in parts + ["All"]:
        some = [r for r in table if p in ("All", r["part"])]
        n = Counter(r["stage"] for r in some)
        out.append(f"| {p} | " + " | ".join(str(n[s]) for s in STAGES)
                   + f" | {len(some)} | {sum(bool(r['open']) for r in some)} | {sum(bool(r['n']) for r in some)} |")
    for p in parts:
        out += ["", f"## {p}", "", "| Topic | Question | Stage | Form | Needs | Taught in | Read |", "|---|---|---|---|---|---|---|"]
        for r in table:
            if r["part"] == p:
                read = [f"[SEP](https://plato.stanford.edu/entries/{r['entry']}/)"] + r["modern"]
                read += [re.sub(r"^(\d+)", r"[Gutenberg \1](https://www.gutenberg.org/ebooks/\1)", o) for o in r["open"]]
                out.append(f"| {r['topic']} | {r['question']} | {STAGES[r['stage']]} | {r['form']} | "
                           f"{', '.join(by[n]['topic'] for n in r['needs'])} | {', '.join(r['at'])} | {'; '.join(read)} |")
    return "\n".join(out) + "\n"


def page(table):
    data = json.dumps([{k: r[k] for k in FIELDS + ["part", "leads", "n"]} for r in table], ensure_ascii=False)
    return (HERE / "map.template.html").read_text(encoding="utf-8").replace("/*DATA*/[]", data.replace("</", "<\\/"))


def main():
    table = rows()
    faults = check(table, library())
    print("\n".join(faults) or f"{len(table)} topics, no fault")
    for name, make in (("table.md", text), ("map.html", page)):
        if "--write" in sys.argv:
            (HERE / name).write_text(make(table), encoding="utf-8")
        elif (HERE / name).read_text(encoding="utf-8") != make(table):
            faults.append(name)
            print(f"{name} is not up to date: run with --write")
    return bool(faults)


if __name__ == "__main__":
    sys.exit(main())
