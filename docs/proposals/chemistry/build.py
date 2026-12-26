"""Make map.md from inquiries.txt and courses.txt, and find what does not fit.

Run from the root: python3 docs/proposals/chemistry/build.py [--write]
"""
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import levels  # noqa: E402

FIELDS = "id question stage readings courses needs mathematics physics support does".split()
SUPPORT = {"F": "follows", "C": "calculated", "B": "balanced", "O": "only one", "M": "measured", "I": "inferred",
           "R": "reported"}


def lines(name):
    return [x for x in (HERE / name).read_text().splitlines() if x and not x.startswith("#")]


# Inquiries of the physics map and its mathematics that are not on this branch yet (PR 1718).
ELSEWHERE = {w for line in lines("physics-inquiries.txt") for w in line.split()}


def words(cell):
    return [w for w in cell.split() if w != "-"]


def read():
    treatises, inquiries = [], []
    for line in lines("inquiries.txt"):
        if line.startswith("="):
            treatises.append([c.strip() for c in line[1:].split("|")])
            continue
        cells = [c.strip() for c in line.split("|")]
        if len(cells) != len(FIELDS):
            sys.exit(f"{len(cells)} fields instead of {len(FIELDS)}: {line[:60]}")
        q = dict(zip(FIELDS, cells), treatise=treatises[-1][0])
        for f in ("courses", "needs", "mathematics", "physics", "support"):
            q[f] = words(q[f])
        q["readings"] = int(q["readings"])
        inquiries.append(q)
    courses = {c: (title, stage) for c, title, stage in ([x.strip() for x in l.split("|")] for l in lines("courses.txt"))}
    left = dict([x.strip() for x in l.split("|")] for l in lines("left-out.txt"))
    return treatises, inquiries, courses, left


def faults(inquiries, courses, left, plan):
    out, ids = [], [q["id"] for q in inquiries]
    out += [f"{i} is used twice" for i, n in Counter(ids).items() if n > 1]
    out += [f"{i} is already an inquiry of the plan" for i in ids if i in plan]
    covered = {c for q in inquiries for c in q["courses"]}
    out += [f"no inquiry carries {c}, {courses[c][0]}" for c in courses if c not in covered and c not in left]
    out += [f"{c} is left out and carried" for c in left if c in covered]
    for q in inquiries:
        out += [f"{q['id']}: no course {c}" for c in q["courses"] if c not in courses]
        out += [f"{q['id']}: no chemistry {n}" for n in q["needs"] if n not in ids]
        out += [f"{q['id']}: no inquiry {n}" for n in q["mathematics"] + q["physics"] if n not in plan | ELSEWHERE]
        out += [f"{q['id']}: no kind of support {s}" for s in q["support"] if s not in SUPPORT]
        if q["stage"] not in "BM":
            out.append(f"{q['id']}: stage {q['stage']}")
        stages = {p["id"]: p["stage"] for p in inquiries}
        out += [f"{q['id']} is for a Bachelor and needs {n}, which is for a Master" for n in q["needs"]
                if q["stage"] == "B" and stages.get(n) == "M"]
        if q["stage"] == "M" and any(courses.get(c, ("", ""))[1] == "B" and c.startswith("C-I") for c in q["courses"]):
            if not any(courses[c][1] == "M" for c in q["courses"]):
                out.append(f"{q['id']} is for a Master and only first-year courses carry it")
    return out


def order(inquiries):
    """Rounds in which everything needed comes earlier. A circle stops the program."""
    done, rounds, rest = set(), [], list(inquiries)
    while rest:
        now = [q for q in rest if set(q["needs"]) <= done]
        if not now:
            sys.exit("a circle among " + ", ".join(q["id"] for q in rest))
        rounds.append(now)
        done |= {q["id"] for q in now}
        rest = [q for q in rest if q["id"] not in done]
    return rounds


def without_physics(inquiries):
    free, grows = set(), True
    while grows:
        new = {q["id"] for q in inquiries if not q["physics"] and set(q["needs"]) <= free} - free
        free, grows = free | new, bool(new)
    return free


def page(treatises, inquiries, courses, left, rounds):
    total = lambda s: (sum(q["stage"] == s for q in inquiries), sum(q["readings"] for q in inquiries if q["stage"] == s))
    (b, br), (m, mr) = total("B"), total("M")
    out = ["<!-- Made by build.py from inquiries.txt, courses.txt and left-out.txt. Do not edit. -->", "",
           "# Chemistry, inquiry by inquiry", "",
           f"{len(treatises)} treatises, {len(inquiries)} inquiries, about {br + mr} readings: {b} inquiries with {br} "
           f"readings for a Bachelor's degree, {m} with {mr} for a Master's. How to read it is in [README.md](README.md).", ""]
    for tid, title, about in treatises:
        out += [f"## {title}", "", about, "",
                "| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |",
                "|---|---|---:|---|---|---|---|---|---|"]
        for q in inquiries:
            if q["treatise"] == tid:
                code = lambda xs: ", ".join(f"`{x}`" for x in xs) or "–"
                out.append(f"| **{q['question']}** `{q['id']}` | {'BSc' if q['stage'] == 'B' else 'MSc'} | {q['readings']} | "
                           f"{', '.join(SUPPORT[s] for s in q['support'])} | {q['does']} | {code(q['needs'])} | "
                           f"{code(q['mathematics'])} | {code(q['physics'])} | {', '.join(q['courses'])} |")
        out.append("")
    out += ["## The order", "", "Each round needs only the rounds before it.", ""]
    out += [f"{n}. " + ", ".join(f"`{q['id']}`" for q in r) for n, r in enumerate(rounds, 1)]
    free = [q["id"] for q in sum(rounds, []) if q["id"] in without_physics(inquiries)]
    out += ["", "## What can begin before physics", "",
            "These inquiries, and everything in chemistry that they need, ask for no inquiry of physics.", "",
            ", ".join(f"`{i}`" for i in free) + "."]
    first = Counter(q["support"][0] for q in inquiries)
    has = Counter(s for q in inquiries for s in q["support"])
    out += ["", "## Kinds of support", "", "| Kind | Inquiries that lean on it first | Inquiries that use it |", "|---|---:|---:|"]
    out += [f"| {SUPPORT[s]} | {first[s]} | {has[s]} |" for s in SUPPORT]
    out += ["", "## Course by course", "", "| Code | Course | Carried by |", "|---|---|---|"]
    for c, (title, _) in courses.items():
        by = ", ".join(f"`{q['id']}`" for q in inquiries if c in q["courses"])
        out.append(f"| {c} | {title} | {by or 'Left out. ' + left[c]} |")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    treatises, inquiries, courses, left = read()
    trees, _ = levels.load(traced=False)
    plan = {q["id"] for t in trees for s in t["treatises"] for q in s["inquiries"]}
    found = faults(inquiries, courses, left, plan)
    text = page(treatises, inquiries, courses, left, order(inquiries))
    target = HERE / "map.md"
    if "--write" in sys.argv:
        target.write_text(text)
    elif not target.exists() or target.read_text() != text:
        found.append("map.md is out of date; run with --write")
    print("\n".join(found) or "the map fits")
    sys.exit(bool(found))
