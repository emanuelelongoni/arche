"""Join courses.txt, topics.txt and plan.yaml into table.md and plan.md, and find what does not fit.
Run from the root: python3 docs/proposals/linguistics/build.py --write"""
import fnmatch
import os
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tools"))
import levels  # noqa: E402

NAMES = ["MIT", "Edinburgh", "Cambridge", "Oxford", "UCLA"]
ELSEWHERE = {"philosophy": "the philosophy map", "portraits": "portraits of languages (level 5)",
             "assignment": "an assignment", "left out": "left out"}
MADE = "<!-- Made by build.py from courses.txt, topics.txt and plan.yaml. Do not edit. -->"


def lines(name):
    """The rows of a file as (heading, cells)."""
    part = ""
    for line in (HERE / name).read_text().splitlines():
        if line.startswith("="):
            part = line[1:].strip()
        elif line and not line.startswith("#"):
            yield part, [c.strip() for c in line.split("|")]


def library():
    """Ids of the statements and definitions in the library."""
    found = subprocess.run(["grep", "-rlE", "^kind: (statement|definition)$", str(ROOT / "library/atoms")],
                           capture_output=True, text=True, check=True).stdout
    return sorted(os.path.basename(f)[:-5] for f in found.splitlines())


def read():
    faults, topics, courses = [], {}, []
    for part, (key, name, places, atoms, lacks) in lines("topics.txt"):
        if key in topics:
            faults.append(f"topic {key} stands twice")
        places = [p.strip() for p in places.split(",")]
        topics[key] = dict(id=key, part=part, name=name, atoms=atoms.split(), lacks=lacks, where=defaultdict(list), guessed=[],
                           inquiries=[p for p in places if not p.startswith(">")],
                           elsewhere=[p[1:] for p in places if p.startswith(">")], levels=set())
    for part, (code, level, title, about) in lines("courses.txt"):
        school = next(n for n in NAMES if part.startswith(n))
        out = about.startswith("-")
        courses.append(dict(school=school, code=code, level=level, title=title, out=about[1:].strip() if out else ""))
        for key in [] if out else about.split():
            guess, key = key.endswith("?"), key.rstrip("?")
            if key not in topics:
                faults.append(f"{school} {code}: no topic {key}")
                continue
            if guess:
                topics[key]["guessed"].append(f"{school} {code}")
                continue
            topics[key]["where"][school].append(code)
            topics[key]["levels"] |= {"U", "G"} if level == "B" else {level}
    return faults, topics, courses


def check(topics, plan, ids):
    faults = []
    ours = [q for t in plan["treatises"] for q in t["inquiries"]]
    names = {q["id"] for q in ours}
    trees, _ = levels.load(traced=False)
    maths = {q["id"] for t in trees for s in t["treatises"] for q in s["inquiries"]}
    used = {q for t in topics.values() for q in t["inquiries"]}
    faults += [f"inquiry {n} stands twice" for n, k in Counter(q["id"] for q in ours).items() if k > 1]
    faults += [f"inquiry {n} serves no topic" for n in sorted(names - used)]
    faults += [f"no inquiry {n} in the plan" for n in sorted(used - names)]
    faults += [f"{q['id']}: no mathematical inquiry {q['maths']}" for q in ours if q["maths"] != "-" and q["maths"] not in maths]
    for t in topics.values():
        if not t["where"]:
            faults.append(f"no course teaches {t['id']}")
        if not t["inquiries"] and not t["elsewhere"]:
            faults.append(f"{t['id']} has no place")
        faults += [f"{t['id']}: unknown place {e}" for e in t["elsewhere"] if e not in ELSEWHERE]
        faults += [f"{t['id']}: no atom matches {p}" for p in t["atoms"] if not fnmatch.filter(ids, p)]
        t["n"] = len({i for p in t["atoms"] for i in fnmatch.filter(ids, p)})
    return faults


def table(topics, courses):
    out = [MADE, "", "# Topic by topic", "",
           "How to read the columns is explained in [README.md](README.md). The titles of the courses are in [courses.txt](courses.txt).", ""]
    for part in dict.fromkeys(t["part"] for t in topics.values()):
        out += [f"## {part}", "", "| Topic | Stage | Taught in | Place in the plan | Mathematics in the library | Missing as mathematics |",
                "|---|---|---|---|---:|---|"]
        for t in (t for t in topics.values() if t["part"] == part):
            where = "; ".join(f"{s} {', '.join(c)}" for s, c in t["where"].items())
            where += f" (perhaps also {', '.join(t['guessed'])})" if t["guessed"] else ""
            place = ", ".join([f"[{q}](plan.md#{q})" for q in t["inquiries"]] + [ELSEWHERE[e] for e in t["elsewhere"]])
            stage = "BA" if "U" in t["levels"] else "MA"
            out.append(f"| {t['name']} | {stage} | {where} | {place} | {t['n'] or '–'} | {t['lacks']} |")
        out.append("")
    out += ["## Courses without a topic", "", "| Department | Course | Why |", "|---|---|---|"]
    out += [f"| {c['school']} | {c['code']} {c['title']} | {c['out']} |" for c in courses if c["out"]]
    return "\n".join(out) + "\n"


def outline(plan, topics):
    out = [MADE, "", "# The outline", "", "An outline says that a place is wanted. It is not enough to write from, and no sentence here has been "
           "checked for a page. What the lines mean is explained in [README.md](README.md).", ""]
    for n, t in enumerate(plan["treatises"], 1):
        out += [f"## {n}. {t['title']}", "", t["argument"], ""]
        for q in t["inquiries"]:
            out += [f'<a id="{q["id"]}"></a>', "", f"### {q['question']}", ""]
            out += [f"{i}. {r}" for i, r in enumerate(q["readings"], 1)] + [""]
            out += [f"- **Open:** {q['open']}", f"- **What the reader works on:** {q['shown']}"]
            if q["maths"] != "-":
                out.append(f"- **Mathematics that helps:** `{q['maths']}`")
            if "with" in q:
                out.append(f"- **Shared with:** {q['with']}")
            out += [f"- **Source to begin with:** {s}" for s in q.get("sources", [])]
            out.append("- **Topics:** " + "; ".join(x["name"] for x in topics.values() if q["id"] in x["inquiries"]))
            out.append("")
    return "\n".join(out).rstrip() + "\n"


def main():
    plan = yaml.safe_load((HERE / "plan.yaml").read_text())
    faults, topics, courses = read()
    faults += check(topics, plan, library())
    pages = {"table.md": table(topics, courses), "plan.md": outline(plan, topics)}
    for name, page in pages.items():
        if "--write" in sys.argv:
            (HERE / name).write_text(page)
        elif not (HERE / name).exists() or (HERE / name).read_text() != page:
            faults.append(f"{name} is out of date, run with --write")
    print("\n".join(faults) or "everything fits")
    ours = [q for t in plan["treatises"] for q in t["inquiries"]]
    stage = Counter("BA" if "U" in t["levels"] else "MA" for t in topics.values())
    everywhere = [t["name"] for t in topics.values() if len(t["where"]) == len(NAMES)]
    print(f"{len(courses)} courses, {sum(bool(c['out']) for c in courses)} without a topic; {Counter(c['school'] for c in courses)}")
    print(f"{len(topics)} topics {dict(stage)}; {sum(bool(t['inquiries']) for t in topics.values())} have an inquiry; "
          f"{sum(bool(t['n']) for t in topics.values())} rest on mathematics in the library, {sum(bool(t['lacks']) for t in topics.values())} lack some")
    print(f"{len(plan['treatises'])} treatises, {len(ours)} inquiries, {sum(len(q['readings']) for q in ours)} readings")
    print("taught by", dict(Counter(len(t["where"]) for t in topics.values())), "departments")
    print(f"taught by all five: {'; '.join(everywhere)}")
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
