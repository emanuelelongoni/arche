#!/usr/bin/env python3
"""Check the proposed units of levels 1 to 6 and write their pages.

    python3 tools/levels.py            # check, then report what each iteration needs
    python3 tools/levels.py --write    # also renew docs/proposals/levels/pages
    python3 tools/levels.py --order    # trace the order of the undesigned readings again, into order.yaml
    python3 tools/levels.py --why fibres/equal-cosets    # every link that the proofs give one reading
    python3 tools/levels.py --ready [linear topology]    # the readings that can be written now, the lowest first
    python3 tools/levels.py --joined [linear topology]   # how the written readings are joined to other trees, the loneliest first

Reads docs/proposals/levels/units/*.yaml (trees, treatises, inquiries, readings), designs/*.yaml (inquiries
designed in full, one file each), order.yaml (the traced order) and arcs.yaml (arcs, turns, iterations).
Exit code 1 if a name is used twice, a link names nothing, the order of the readings is circular, a designed
inquiry breaks the form that README.md describes, or a page is out of date. An atom or a finished reading that
this branch does not hold is an error in a designed inquiry. Elsewhere it is reported, because many wait on
open pull requests.
"""
import collections
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
HERE = ROOT / "docs/proposals/levels"
KINDS = ["statement", "definition", "example", "proof", "construction", "refuted-claim", "comparison", "explanation"]
ROLES = {"spine": "", "tangent": " *(tangent)*", "bridge": " *(bridge)*"}
Loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
# What a designed reading shows beside its statements, and the kinds of atom allowed under each heading.
SHOWN = {"terms": {"definition", "object"}, "proofs": {"proof"},
         "examples": {"example", "witness", "construction", "comparison", "representation"},
         "refutes": {"refuted-claim"}, "compares": {"comparison", "technique", "explanation"}}
MOST = 9  # statements in one designed reading
SHARE = 4  # a traced link is a need when one in this many of the reading's proved statements uses it


def read(path):
    return yaml.load(path.read_text(encoding="utf-8"), Loader)


def load(here=HERE, traced=True):
    """(trees, plan). A file designs/<inquiry>.yaml supplies everything about its inquiry but the place."""
    trees, plan = [read(f) for f in sorted((here / "units").glob("*.yaml"))], read(here / "arcs.yaml")
    designs = {f.stem: read(f) for f in sorted((here / "designs").glob("*.yaml"))}
    for t in trees:
        for s in t["treatises"]:
            s["inquiries"] = [{"id": q["id"], "designed": True, **designs.pop(q["id"])} if q["id"] in designs else q
                              for q in s["inquiries"]]
    plan["homeless"] = sorted(designs)
    old = here / "order.yaml"
    plan["order"] = (read(old) or {}) if traced and old.exists() else {}
    return trees, plan


def name(q, r):
    return f"{q['id']}/{r['id']}"


def needs(trees, plan):
    """reading -> {reading it needs: reason}. A designed reading states its own, the others are traced."""
    out = {}
    for *_, q in walk(trees):
        for r in q["readings"]:
            out[name(q, r)] = (r.get("needs") or {}) if q.get("designed") else plan["order"].get(name(q, r), {})
    return out


def before(start, links):
    """Every reading that must be read before this one."""
    seen, todo = set(), list(links.get(start, ()))
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo += links.get(n, ())
    return seen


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
    readings = {name(q, r) for *_, q in units for r in q["readings"]}
    faults += [f"designs/{i}.yaml: no such inquiry in units/" for i in plan.get("homeless", [])]

    def names(where, ids, among=known):
        faults.extend(f"{where}: no such unit: {i}" for i in ids if i not in among)

    for _, _, q in units:
        faults += [f"{q['id']}: the order stands on the readings, not on the inquiry: {k}" for k in ("after", "with") if k in q]
        if q.get("designed"):
            faults += form(q)
        faults += [f"{q['id']}: reading named twice: {i}"
                   for i, n in collections.Counter(r["id"] for r in q["readings"]).items() if n > 1]
        for r in q["readings"]:
            names(name(q, r), r.get("joins", []))
            for key in ("needs", "helps", "leads"):
                names(name(q, r), r.get(key) or {}, readings)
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
    faults += [f"order.yaml: no such reading: {i}" for k, v in plan["order"].items() for i in [k, *v] if i not in readings]
    ring = circle(needs(trees, plan))
    if ring:
        faults.append("the order is circular: " + " needs ".join(ring))
    return faults


def form(q):
    """What is missing or wrong in the form of a designed inquiry. README.md says what each field is for."""
    faults = [f"{q['id']}: designed, but without {k}" for k in ("title", "question", "answer", "belongs", "readings") if not q.get(k)]
    place = {r["id"]: n for n, r in enumerate(q.get("readings", []))}
    for n, r in enumerate(q.get("readings", [])):
        me = name(q, r)
        faults += [f"{me}: designed, but without {k}" for k in ("question", "answer", "opening", "able") if not r.get(k)]
        faults += [f"{me}: {len(r['atoms'])} statements, at most {MOST}"] if len(r["atoms"]) > MOST else []
        faults += [f"{me}: {k} gives no reason for {i}" for k in ("needs", "helps", "leads", "leaves")
                   for i, why in (r.get(k) or {}).items() if not (isinstance(why, str) and why.strip())]
        both = set(r.get("needs") or {}) & set(r.get("helps") or {})
        faults += [f"{me}: both needs and helps: {i}" for i in sorted(both)]
        for i in r.get("needs") or {}:
            home, _, which = i.partition("/")
            if home == q["id"] and place.get(which, -1) >= n:
                faults.append(f"{me}: needs {i}, which does not come before it")
        faults += [f"{me}: both shown and left out: {a}" for a in r.get("leaves", {}) if a in r["atoms"]]
        faults += [f"{me}: unknown heading under shows: {k}" for k in (r.get("shows") or {}) if k not in SHOWN]
    return faults


def atoms(root=ROOT):
    """atom id -> (kind, statement it proves or None, ids it cites), for the whole library."""
    out = {}
    for f in (root / "library/atoms").glob("*/*.yaml"):
        d = read(f)
        cited = {r["atom"] for key in ("requires", "cited_uses") for r in d.get(key) or []}
        out[d["id"]] = d["kind"], d.get("proves"), cited | set(re.findall(r"\[\[([^\]|]+)", d.get("body") or ""))
    return out


def held(trees, library, root=ROOT):
    """Faults of the designed inquiries against the library: an atom or a finished reading that is not there."""
    faults = []
    for *_, q in walk(trees):
        for r in q["readings"] if q.get("designed") else []:
            me, shows = name(q, r), r.get("shows") or {}
            for key, kinds in [("atoms", {"statement"}), ("leaves", {"statement"}), *((k, SHOWN[k]) for k in shows if k in SHOWN)]:
                for a in r.get(key) or [] if key in ("atoms", "leaves") else shows[key]:
                    if a not in library:
                        faults.append(f"{me}: no such atom: {a}")
                    elif library[a][0] not in kinds:
                        faults.append(f"{me}: {a} is a {library[a][0]}, listed under {key}")
            if r.get("exists") and not (root / "library/developments" / (r["exists"] + ".md")).exists():
                faults.append(f"{me}: no such finished reading: {r['exists']}")
    placed = {r.get("exists") for *_, q in walk(trees) if q.get("designed") for r in q["readings"]}
    faults += [f"{f.stem}: written, and in no designed inquiry" for f in sorted((root / "library/developments").glob("dev.*.md")) if f.stem not in placed]
    return faults


def trace(trees, library):
    """reading -> {reading: [(statement, atom its proof cites), ...]}, all that the proofs say about the order.

    Each statement counts with the proof that reaches into the fewest other inquiries. A statement listed in
    several readings is at home in the first one on a spine, else in the first tangent, else in the first bridge.
    """
    proofs, homes, listed = collections.defaultdict(list), collections.defaultdict(list), []
    for a, (kind, proves, cited) in sorted(library.items()):
        if kind == "proof":
            proofs[proves].append(cited)
    for *_, q in walk(trees):
        for r in q["readings"]:
            listed.append((q["id"], name(q, r), r))
            for a in [*r["atoms"], *r.get("leaves", {})]:
                homes[a].append((list(ROLES).index(r["role"]), len(listed), q["id"], name(q, r)))
    out = {}
    for inquiry, me, r in listed:
        links = collections.defaultdict(list)
        for s in r["atoms"]:
            ways = []
            for cited in proofs[s]:
                way = {}
                for a in cited & homes.keys():
                    if all(h[3] != me for h in homes[a]):
                        way[a] = min([h for h in homes[a] if h[2] == inquiry] or homes[a])
                ways.append((len({h[2] for h in way.values()} - {inquiry}), len(set(way.values())), sorted(way.items())))
            for a, h in min(ways)[2] if ways else []:
                links[h[3]].append((s, a))
        out[me] = {h: sorted(e) for h, e in links.items()}
    return out, {me: sum(1 for s in r["atoms"] if proofs[s]) for _, me, r in listed}


def order(trees, library):
    """The traced needs, without a circle: reading -> {reading: reason}, for the readings nobody has designed.

    A link that only a few statements use is left out, for a reader can go round it: `--why` shows it. Links are
    taken in from the best supported down, and one that would close a circle is left out as well.
    """
    links, proved = trace(trees, library)
    designed = needs(trees, {"order": {}})
    mine = {name(q, r) for *_, q in walk(trees) if q.get("designed") for r in q["readings"]}
    place = {me: n for n, me in enumerate(links)}
    ranked = []
    for me, to in links.items():
        for h, e in to.items() if me not in mine else []:
            users = len({s for s, _ in e})
            if users * SHARE >= proved[me]:
                ranked.append((-users / proved[me], place[h] > place[me], place[me], place[h], me, h, e, users))
    out, left = {me: dict(designed[me]) if me in mine else {} for me in links}, []
    for *_, me, h, e, users in sorted(ranked):
        if me == h or me in before(h, out):
            left.append((me, h))
            continue
        out[me][h] = f"{e[0][0]} uses {e[0][1]}" + (f", and {users - 1} more" if users > 1 else "")
    return {me: dict(sorted(to.items())) for me, to in out.items() if to and me not in mine}, left


def pages(trees, plan):
    """file name -> text. Depends on the YAML only, never on which atoms have been merged."""
    head = "<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->\n"
    home = {q["id"]: (t, q) for t, _, q in walk(trees)}
    when = {i: n for n, ids in iterations(trees, plan).items() for i in ids}
    link = lambda i, near=None: f"[{home[i][1]['question']}]({'' if home[i][0] is near else home[i][0]['id'] + '.md'}#{i})"
    asks = {name(q, r): (t, q, r) for t, _, q in walk(trees) for r in q["readings"]}
    must = needs(trees, plan)

    def to(i, near):
        t, q, r = asks[i]
        return f"[{r['question']}]({'' if t is near else t['id'] + '.md'}#{q['id']})"

    out = {}
    for t in trees:
        L = [head, f"# {t['title']}", "", t["shape"], ""]
        for s in t["treatises"]:
            L += [f"## {s['title']}", "", s["about"], ""]
            L += [f"- Missing for the whole treatise, {g['kind']}: {g['what']}. {g['why']}" for g in s.get("missing", [])]
            for q in s["inquiries"]:
                L += [f'<a id="{q["id"]}"></a>', "", f"### {q['question']}", ""]
                if q.get("designed"):
                    L += [q["answer"].strip(), "", f"*What belongs here.* {q['belongs'].strip()}", ""]
                L += [f"- *Missing, {g['kind']}:* {g['what']}. {g['why']}" for g in q.get("missing", [])]
                if not q["readings"]:
                    L.append("- No reading can be written yet.")
                for n, r in enumerate(q["readings"], 1):
                    done = f" **Exists:** `{r['exists']}`." if r.get("exists") else ""
                    L.append(f"{n}. **{r['question']}**{ROLES[r['role']]}{done} {len(r['atoms'])} atoms.")
                    L += [f"   - *{word}:* {' '.join(r[key].split())}" for word, key in (("Answer", "answer"), ("Opening", "opening")) if r.get(key)]
                    L += [f"   - *Afterwards the reader can* {' '.join(x.split())}" for x in r.get("able", [])]
                    first = must[name(q, r)]
                    if q.get("designed"):
                        L += [f"   - *{word}* {to(i, t)}: {' '.join(why.split())}" for word, key in (("Needs", "needs"), ("Helped by", "helps"), ("Leads to", "leads"))
                              for i, why in (r.get(key) or {}).items()]
                    elif first:
                        L.append("   - *Needs, traced:* " + " · ".join(to(i, t) for i in first))
                    if r.get("joins"):
                        L.append("   - Joins: " + " · ".join(link(i, t) for i in r["joins"]))
                    L += [f"   - *Missing, {g['kind']}:* {g['what']}. {g['why']}" for g in r.get("missing", [])]
                    if r.get("note"):
                        L.append(f"   - *For the writer:* {' '.join(r['note'].split())}")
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


def to_write(trees, plan, only=()):
    """(height, tree, name, question) of every reading that is designed, has its atoms, and stands on written readings alone.

    The height is the number of readings one below the other that lead to it, over all trees, so the lowest come first.
    """
    links = needs(trees, plan)
    designed = {name(q, r): (t, r) for t, _, q in walk(trees) if q.get("designed") for r in q["readings"]}
    high = {}

    def height(n):
        if n not in high:
            high[n] = 1 + max((height(m) for m in links.get(n, ())), default=-1)
        return high[n]

    return sorted((height(n), t["id"], n, r["question"]) for n, (t, r) in designed.items()
                  if (not only or t["id"] in only) and not r.get("exists") and not r.get("missing")
                  and all(designed.get(m, (0, {}))[1].get("exists") for m in links[n]))


def joined(trees, only=()):
    """(number, tree, name, out, in): the readings of other trees to which a written reading points, and those that point to it.

    A need, a help, a lead and a link in the text each count, and the same pair counts once.
    """
    home = {name(q, r): t["id"] for t, _, q in walk(trees) for r in q["readings"]}
    pages = {r["exists"]: name(q, r) for *_, q in walk(trees) for r in q["readings"] if "exists" in r}
    pairs = {(m, name(q, r)) for *_, q in walk(trees) for r in q["readings"] for key in ("needs", "helps") for m in r.get(key) or {}}
    pairs |= {(name(q, r), m) for *_, q in walk(trees) for r in q["readings"] for m in r.get("leads") or {}}
    for page, me in pages.items():
        path = ROOT / "library/developments" / (page + ".md")
        text = path.read_text(encoding="utf-8") if path.exists() else ""
        pairs |= {(me, pages[x]) for x in re.findall(r"\(/read/([\w.-]+?)(?:#[\w-]+)?\)", text) if x in pages}
    across = {(a, b) for a, b in pairs if a in home and b in home and home[a] != home[b]}
    rows = []
    for me in pages.values():
        if not only or home[me] in only:
            out, back = sorted(b for a, b in across if a == me), sorted(a for a, b in across if b == me)
            rows.append((len({*out, *back}), home[me], me, out, back))
    return sorted(rows)


def main(argv):
    trees, plan = load(traced="--order" not in argv)
    for flag in ("--ready", "--joined"):
        if flag in argv:
            only = argv[argv.index(flag) + 1:]
            wrong = set(only) - {t["id"] for t in trees}
            if wrong:
                print("no such tree:", ", ".join(sorted(wrong)))
                return 1
            if flag == "--ready":
                for high, tree, me, question in to_write(trees, plan, only):
                    print(f"{high:3}  {tree:14} {me}: {question}")
            else:
                for n, tree, me, out, back in joined(trees, only):
                    print(f"{n:3}  {tree:14} {me}: to {', '.join(out) or 'none'}; from {', '.join(back) or 'none'}")
            return 0
    library = atoms()
    if "--why" in argv:
        links, proved = trace(trees, library)
        me = argv[argv.index("--why") + 1]
        print(f"{me}: {proved[me]} statements with a proof")
        for h, e in sorted(links[me].items(), key=lambda x: -len(x[1])):
            print(f"  {h}: " + "; ".join(f"{s} uses {a}" for s, a in e))
        return 0
    if "--order" in argv:
        plan["order"], left = order(trees, library)
        text = yaml.dump(plan["order"], Dumper=getattr(yaml, "CSafeDumper", yaml.SafeDumper), allow_unicode=True, sort_keys=False, width=1000)
        (HERE / "order.yaml").write_text("# Made by tools/levels.py --order from the proofs. Nobody has read these links one by one.\n" + text, encoding="utf-8")
        print(f"order.yaml: {sum(map(len, plan['order'].values()))} links; left out because they close a circle: {len(left)}")
        for me, h in left:
            print(f"  {me} and {h}")
    faults = check(trees, plan) + held(trees, library)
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
    have = set(library)
    used = {a for r in readings for a in [*r["atoms"], *r.get("leaves", {})]}
    print(f"{len(plan['arcs'])} arcs, {len(trees)} trees, {sum(len(t['treatises']) for t in trees)} treatises, {len(units)} inquiries, "
          f"{len(readings)} readings ({len(exist)} written)")
    print(f"{sum(1 for *_, q in units if q.get('designed'))} inquiries designed in full, with "
          f"{sum(len(q['readings']) for *_, q in units if q.get('designed'))} readings")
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
