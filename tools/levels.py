#!/usr/bin/env python3
"""Check the proposed units of levels 1 to 6 and write their pages.

    python3 tools/levels.py            # check, then report what each iteration needs
    python3 tools/levels.py --write    # also renew docs/proposals/levels/pages

Reads docs/proposals/levels/units/*.yaml (trees, treatises, inquiries, readings) and arcs.yaml (arcs, turns,
iterations). Exit code 1 if a name is used twice, a link names nothing, the order of the inquiries is
circular, or a page is out of date. An atom or a finished reading that this branch does not hold is
reported and is no error, because many wait on open pull requests.
"""
import collections
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
HERE = ROOT / "docs/proposals/levels"
KINDS = ["statement", "definition", "example", "proof", "construction", "refuted-claim", "comparison", "explanation"]
ROLES = {"spine": "", "tangent": " *(tangent)*", "bridge": " *(bridge)*"}
Loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


def load(here=HERE):
    trees = [yaml.load(f.read_text(encoding="utf-8"), Loader) for f in sorted((here / "units").glob("*.yaml"))]
    return trees, yaml.load((here / "arcs.yaml").read_text(encoding="utf-8"), Loader)


def walk(trees):
    """(tree, treatise, inquiry) for every inquiry."""
    return [(t, s, q) for t in trees for s in t["treatises"] for q in s["inquiries"]]


def gaps(trees):
    """(tree, inquiry id or None, treatise, question it serves, gap) for every missing atom."""
    for t in trees:
        for s in t["treatises"]:
            for g in s.get("missing", []):
                yield t, None, s, s["title"], g
            for q in s["inquiries"]:
                for unit in [q, *q["readings"]]:
                    for g in unit.get("missing", []):
                        yield t, q["id"], s, unit["question"], g


def circle(after):
    """One circle in the relation, or None."""
    state = {}
    for start in after:
        path, stack = [], [(start, False)]
        while stack:
            node, leave = stack.pop()
            if leave:
                state[node] = 2
                path.pop()
            elif state.get(node) == 1:
                return path[path.index(node):] + [node]
            elif not state.get(node):
                state[node] = 1
                path.append(node)
                stack.append((node, True))
                stack += [(n, False) for n in after.get(node, []) if state.get(n) != 2]
    return None


def step(entry):
    return next(iter(entry.items()))


def iterations(trees, plan):
    """iteration number -> ids of the inquiries that it adds. The last number holds all the rest."""
    of, out, seen = collections.defaultdict(list), {}, set()
    for _, s, q in walk(trees):
        of[s["id"]].append(q["id"])
    for it in plan["iterations"]:
        ids = [*it.get("inquiries", []), *(i for s in it.get("treatises", []) for i in of[s])]
        out[it["n"]] = [i for i in dict.fromkeys(ids) if i not in seen]
        seen.update(ids)
    out[max(out) + 1] = [q["id"] for *_, q in walk(trees) if q["id"] not in seen]
    return out


def check(trees, plan):
    faults, units = [], walk(trees)
    inquiries = [q["id"] for *_, q in units]
    treatises = [s["id"] for t in trees for s in t["treatises"]]
    for what, ids in (("tree", [t["id"] for t in trees]), ("treatise", treatises), ("inquiry", inquiries),
                      ("arc", [a["id"] for a in plan["arcs"]]), ("turn", [u["id"] for u in plan["turns"]])):
        faults += [f"{what} named twice: {i}" for i, n in collections.Counter(ids).items() if n > 1]
    known = set(inquiries)

    def names(where, ids, among=known):
        faults.extend(f"{where}: no such unit: {i}" for i in ids if i not in among)

    for _, _, q in units:
        names(q["id"], [*q.get("after", []), *q.get("with", [])])
        faults += [f"{q['id']}: reading named twice: {i}"
                   for i, n in collections.Counter(r["id"] for r in q["readings"]).items() if n > 1]
        for r in q["readings"]:
            names(f"{q['id']}/{r['id']}", r.get("joins", []))
            if r["role"] not in ROLES:
                faults.append(f"{q['id']}/{r['id']}: unknown role {r['role']}")
            if not r["atoms"] and not r.get("missing"):
                faults.append(f"{q['id']}/{r['id']}: neither atoms nor missing atoms")
        if not q["readings"] and not q.get("missing"):
            faults.append(f"{q['id']}: neither readings nor missing atoms")
    faults += [f"unknown kind of atom: {g['kind']} ({g['what'][:50]})" for *_, g in gaps(trees) if g["kind"] not in KINDS]
    for a in plan["arcs"]:
        names("arc " + a["id"], [step(e)[0] for e in a["steps"]])
    for u in plan["turns"]:
        names("turn " + u["id"], [u["root"], *u["through"]])
    for it in plan["iterations"]:
        names(f"iteration {it['n']}", it.get("inquiries", []))
        names(f"iteration {it['n']}", it.get("treatises", []), set(treatises))
    ring = circle({q["id"]: q.get("after", []) for *_, q in units})
    if ring:
        faults.append("the order is circular: " + " needs ".join(ring))
    return faults


def pages(trees, plan):
    """file name -> text. Depends on the YAML only, never on which atoms have been merged."""
    head = "<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->\n"
    home = {q["id"]: (t, q) for t, _, q in walk(trees)}
    when = {i: n for n, ids in iterations(trees, plan).items() for i in ids}
    link = lambda i, near=None: f"[{home[i][1]['question']}]({'' if home[i][0] is near else home[i][0]['id'] + '.md'}#{i})"
    out = {}
    for t in trees:
        L = [head, f"# {t['title']}", "", t["shape"], ""]
        for s in t["treatises"]:
            L += [f"## {s['title']}", "", s["about"], ""]
            L += [f"- Missing for the whole treatise, {g['kind']}: {g['what']}. {g['why']}" for g in s.get("missing", [])]
            for q in s["inquiries"]:
                L += [f'<a id="{q["id"]}"></a>', "", f"### {q['question']}", ""]
                for word, key in (("After", "after"), ("Together with", "with")):
                    if q.get(key):
                        L += [f"{word}: " + " · ".join(link(i, t) for i in q[key]), ""]
                L += [f"- *Missing, {g['kind']}:* {g['what']}. {g['why']}" for g in q.get("missing", [])]
                if not q["readings"]:
                    L.append("- No reading can be written yet.")
                for n, r in enumerate(q["readings"], 1):
                    done = f" **Exists:** `{r['exists']}`." if r.get("exists") else ""
                    L.append(f"{n}. **{r['question']}**{ROLES[r['role']]}{done} {len(r['atoms'])} atoms.")
                    if r.get("joins"):
                        L.append("   - Joins: " + " · ".join(link(i, t) for i in r["joins"]))
                    L += [f"   - *Missing, {g['kind']}:* {g['what']}. {g['why']}" for g in r.get("missing", [])]
                L.append("")
        out[t["id"] + ".md"] = "\n".join(L).rstrip() + "\n"

    L = [head, "# Level 5: arcs, and level 6: the atlas", "", "## Arcs", ""]
    for a in plan["arcs"]:
        L += [f"### {a['title']}", "", a["idea"], ""]
        L += [f"{n}. {link(i)} ({home[i][0]['title']}). {text}" for n, (i, text) in enumerate(map(step, a["steps"]), 1)] + [""]
    L += ["## The seven turns of the atlas", "", "A turn asks one question of everything. The atlas is then read from another root.", ""]
    for u in plan["turns"]:
        L += [f"### {u['title']}", "", f"*{u['question']}* From {link(u['root'])} through " + ", ".join(map(link, u["through"])) + ".", ""]
    out["arcs.md"] = "\n".join(L).rstrip() + "\n"

    rows, by = list(gaps(trees)), collections.defaultdict(list)
    last = max(when.values())
    for t, i, s, unit, g in rows:
        by[when[i] if i else min(when[q["id"]] for q in s["inquiries"])].append((t, unit, g))
    kinds = collections.Counter(g["kind"] for *_, g in rows)
    title = {it["n"]: it["title"] for it in plan["iterations"]}
    L = [head, "# Atoms still to be written", "",
         f"{len(rows)} atoms that the proposed readings need and the library does not hold: "
         + ", ".join(f"{kinds[k]} {k}" for k in KINDS if kinds[k]) + ".", "",
         "They are grouped by the iteration that needs them first. Nobody has checked the wording but its author: "
         "check each statement before an atom is written from it.", ""]
    for n in sorted(by):
        L += [f"## Iteration {n}: {title[n]}" if n in title else "## Later", "",
              f"{len(by[n])} atoms.", ""]
        for t in trees:
            mine = [x for x in by[n] if x[0] is t]
            if mine:
                L += [f"### {t['title']}" + ("" if n == last else f" in iteration {n}"), "", "| Kind | What | For | Why |", "|---|---|---|---|"]
                cell = lambda x: x.replace("|", "\\|")
                L += [f"| {g['kind']} | {cell(g['what'])} | {cell(unit)} | {cell(g['why'])} |" for _, unit, g in mine] + [""]
    out["atoms-to-write.md"] = "\n".join(L).rstrip() + "\n"
    return out


def main(argv):
    trees, plan = load()
    faults = check(trees, plan)
    if not faults:
        made, folder = pages(trees, plan), HERE / "pages"
        if "--write" in argv:
            folder.mkdir(exist_ok=True)
            for f in folder.glob("*.md"):
                if f.name not in made:
                    f.unlink()
            for name, text in made.items():
                (folder / name).write_text(text, encoding="utf-8")
        found = {f.name: f.read_text(encoding="utf-8") for f in folder.glob("*.md")}
        faults += [f"page out of date, run with --write: {n}" for n in sorted(made.keys() | found.keys()) if made.get(n) != found.get(n)]
    for f in faults:
        print("FAULT", f)
    if faults:
        return 1
    units = walk(trees)
    readings = [r for *_, q in units for r in q["readings"]]
    exist = [r["exists"] for r in readings if "exists" in r]
    for name in exist:
        if not (ROOT / "library/developments" / (name + ".md")).exists():
            print("reading not on this branch:", name)
    have = {f.stem for f in (ROOT / "library/atoms").glob("*/*.yaml")}
    used = {a for r in readings for a in r["atoms"]}
    print(f"{len(plan['arcs'])} arcs, {len(trees)} trees, {sum(len(t['treatises']) for t in trees)} treatises, {len(units)} inquiries, "
          f"{len(readings)} readings ({len(exist)} written)")
    print(f"{len(used)} atoms used, {len(used - have)} of them not on this branch; {sum(1 for _ in gaps(trees))} atoms to write")
    by = {q["id"]: q for *_, q in units}
    seen = 0
    for n, ids in iterations(trees, plan).items():
        if not ids:
            continue
        rs = [r for i in ids for r in by[i]["readings"]]
        seen += len(rs)
        free = [r for r in rs if not r.get("missing")]
        ready = [r for r in free if have.issuperset(r["atoms"])]
        print(f"iteration {n}: {len(ids)} inquiries, {len(rs)} readings, {seen} in all; "
              f"{len(free)} have every atom written, {len(ready)} have it on this branch")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
