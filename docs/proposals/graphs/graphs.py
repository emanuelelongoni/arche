#!/usr/bin/env python3
"""Read source/ beside the live plan, and say what is still wrong with the whole. README.md says what the graphs are.

    python3 docs/proposals/graphs/graphs.py                     counts, defects, the gate and the quests
    python3 docs/proposals/graphs/graphs.py find WORD ...       readings that speak of it
    python3 docs/proposals/graphs/graphs.py walk A.N B.N ...    what a road through these readings costs
"""
import collections, re, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import levels as L  # noqa: E402


def live():
    """(readings, inquiries, treatises, trees) of the live plan; a reading knows its needs."""
    trees, plan = L.load()
    need = L.needs(trees, plan)
    R, Q, S, T = {}, {}, {}, {}
    for t in trees:
        T[t["id"]] = {"title": t["title"], "treatises": []}
        for s in t["treatises"]:
            S[t["id"] + "/" + s["id"]] = {"title": s["title"], "about": s["about"] if "about" in s else "", "tree": t["id"], "inquiries": [], "new": False}
            T[t["id"]]["treatises"].append(t["id"] + "/" + s["id"])
            for q in s["inquiries"]:
                S[t["id"] + "/" + s["id"]]["inquiries"].append(q["id"])
                Q[q["id"]] = {"question": q.get("question") or q.get("title"), "treatise": t["id"] + "/" + s["id"], "tree": t["id"],
                              "readings": [], "new": False, "stage": "", "core": "", "usual": "", "held": bool(q["readings"] or q.get("missing"))}
                for r in q["readings"]:
                    n = L.name(q, r)
                    Q[q["id"]]["readings"].append(n)
                    R[n] = {"question": r["question"], "needs": [[x] for x in need[n]], "atoms": r["atoms"], "states": [g["what"] for g in r.get("missing", [])],
                            "inquiry": q["id"], "tree": t["id"], "new": False, "written": bool(r.get("exists")),
                            "leads": {m: " ".join(str(w).split()) for m, w in (r.get("leads") or {}).items()}}
    return R, Q, S, T, plan


def source(R, Q, S, T, files=None):
    """Add the new units. Links stay as written; resolve() turns them into names of readings."""
    q = s = None
    faults = []
    for f in files or sorted((HERE / "source").glob("[0-9]*.txt")):
        for n, line in enumerate(f.read_text().split("\n"), 1):
            line, where = line.strip(), f"{f.name}:{n}"
            if line.startswith("@ "):
                s, title, about = [x.strip() for x in line[2:].split(" | ")]
                if s not in S:
                    tree = s.split("/")[0]
                    S[s] = {"title": title, "about": about, "tree": tree, "inquiries": [], "new": True}
                    T[tree]["treatises"].append(s)
            elif line.startswith("# "):
                i, stage, core, question, usual = [x.strip() for x in line[2:].split(" | ")]
                if i in Q:
                    faults.append(f"{where}: twin: inquiry {i} is there already")
                q = i
                Q[i] = {"question": question, "treatise": s, "tree": S[s]["tree"], "readings": [], "new": True, "stage": stage,
                        "core": core, "usual": usual, "held": True, "opens": []}
                S[s]["inquiries"].append(i)
            elif line.startswith("+ "):  # readings for an inquiry of the live plan that has none
                q = line[2:].strip()
                Q[q].update(opens=[], filled=True)
            elif line.startswith("< "):
                Q[q]["opens"] = line[2:].split()
            elif line.startswith("- "):
                part = [x.strip() for x in line[2:].split(" | ")]
                slug, question, states = part[:3]
                name = f"{q}/{slug}"
                if name in R:
                    faults.append(f"{where}: twin: reading {name}")
                raw = part[3].split() if len(part) > 3 else []
                if not Q[q]["readings"]:
                    raw = Q[q]["opens"] + raw
                elif raw[:1] == ["^"]:  # can be read without the reading before it
                    raw = ["~" + Q[q]["readings"][-1]] + raw[1:]
                else:
                    raw = [Q[q]["readings"][-1]] + raw
                R[name] = {"question": question, "raw": raw, "atoms": [], "states": [x.strip() for x in states.split(";;")], "inquiry": q,
                           "tree": Q[q]["tree"], "new": True, "written": False, "where": where}
                Q[q]["readings"].append(name)
            elif line and not line.startswith("%"):
                faults.append(f"{where}: not understood: {line[:60]}")
    return faults


def resolve(R, Q):
    """Turn links into needs. Returns the links that name nothing and those that name only an inquiry."""
    lost, blunt = [], []
    for name, r in R.items():
        if "raw" not in r:
            continue
        r["needs"], r["meets"] = [], []
        for x in dict.fromkeys(r["raw"]):
            ways, soft = [], x.startswith("~")  # ~ marks an example or a neighbour, which one may meet but does not need
            x = x.lstrip("~")
            for w in x.split("/") if re.fullmatch(r"[\w-]+\.\d+(/[\w-]+\.\d+)*", x) else [x]:
                m = re.fullmatch(r"([\w-]+)\.(\d+)", w)
                if w in R:
                    ways.append(w)
                elif m and m[1] in Q and 0 < int(m[2]) <= len(Q[m[1]]["readings"]):
                    ways.append(Q[m[1]]["readings"][int(m[2]) - 1])
                elif w in Q:
                    blunt.append((name, w))
                else:
                    lost.append((name, w))
            if ways:
                r["meets" if soft else "needs"] += ways if soft else [ways]
    return lost, blunt


def second_doors(R, Q):
    """Needs of live readings that are proposed to become meetings, each with the reason."""
    out = []
    for ab, why in rows("doors.txt"):
        ab, _, other = ab.partition(" = ")
        a, b = (place(x, Q) for x in ab.split(" ~ "))
        ways = [w for w in R[a]["needs"] if b in w] if a in R else []
        if not ways:
            out.append(("door", ab))
            continue
        if other:
            ways[0].append(place(other, Q))
            continue
        R[a]["needs"] = [w for w in R[a]["needs"] if b not in w]
        R[a].setdefault("meets", []).append(b)
        R[a].setdefault("doors", []).append({"to": b, "why": why})
    return out


def live_needs(R, Q):
    """Needs for live readings that are listed without any, and mark those that have none still: their cost is not known."""
    bad = []
    for row in rows("live-needs.txt"):
        a, _, needs = row[0].partition(" < ")
        n = place(a.removesuffix(" -"), Q)
        ways = [place(x, Q) for x in needs.split()]
        if not n or None in ways or R[n]["needs"]:
            bad.append(("live needs", row[0]))
            continue
        R[n]["needs"] = [[w] for w in ways]
        R[n]["first"] = not ways
    for r in R.values():
        r["unpriced"] = not (r["needs"] or r["new"] or r["written"] or r.get("first"))
    return bad


def last_parts(R, Q):
    """Needs of undesigned live pages that only some of their atoms have: the page opens without them, and they are kept as `late`."""
    bad = []
    for ab, atoms in rows("last-parts.txt"):
        a, b = (place(x, Q) for x in ab.split(" ~ "))
        ways = [w for w in R[a]["needs"] if b in w] if a in R else []
        if not ways or not set(atoms.split()) < set(R[a]["atoms"]):
            bad.append(("last part", ab))
            continue
        R[a]["needs"].remove(ways[0])
        R[a].setdefault("late", []).append({"to": b, "for": atoms.split()})
    return bad


def unpriced(goals, R, have=()):
    """Readings below the goals that are listed without needs because nobody has designed them: with them a cost is only a lower bound."""
    return [n for n in closure(goals, R, have) if R[n].get("unpriced")]


def closure(goals, R, have=()):
    """All readings below the goals, apart from those the reader has: the least set that holds the goals and its needs.

    A need with several ways takes one that the reader has, or that the path holds already, and otherwise the first, which is the cheapest.
    Finding the smallest set is NP-hard once needs have alternatives, so this is a path and not always the shortest.
    """
    seen, todo = set(), list(goals)
    while todo:
        n = todo.pop()
        if n in seen or n in have:
            continue
        seen.add(n)
        for ways in R[n]["needs"]:
            todo.append(next((w for w in ways if w in have or w in seen), ways[0]))
    return seen


def rows(name):
    """The lines of a small table in source/, cut at the bars."""
    for line in (HERE / "source" / name).read_text().split("\n"):
        if line.strip() and not line.startswith("%"):
            yield [x.strip() for x in line.split(" | ")]


def place(x, Q):
    """inquiry.N or inquiry/slug -> name of the reading, or None"""
    i, _, n = x.partition(".")
    if "/" in x:
        return x if any(x in q["readings"] for q in Q.values()) else None
    return Q[i]["readings"][int(n) - 1] if i in Q and n.isdigit() and 0 < int(n) <= len(Q[i]["readings"]) else None


def use_held(R):
    """Link a new reading to the live readings where atoms that it will use are at home."""
    home, bad, added = {}, [], 0
    for n, r in R.items():
        for a in r["atoms"]:
            home.setdefault(a, n)
    have = {f.stem for f in (ROOT / "library/atoms").glob("*/*.yaml")}
    for line in (HERE / "source/held.txt").read_text().split("\n"):
        if not line or line.startswith("%"):
            continue
        n, atoms = line.split(": ")
        if n not in R:
            bad.append((n, "no such reading"))
            continue
        for a in atoms.split():
            if a not in have:
                bad.append((n, a))
                continue
            R[n]["atoms"].append(a)
            h = home.get(a)
            if h and h != n and h not in closure([n], R):
                R[n].setdefault("meets", []).append(h)  # a meeting, not a need: a page may say again what it uses
                added += 1
    return bad, added


def tables(Q):
    """Worlds, forces, echoes, gate and quests, with the links that name nothing."""
    import yaml
    lost, G = [], {}

    def at(where, text):
        out = [(x, place(x, Q)) for x in text.split()]
        lost.extend((where, x) for x, n in out if not n)
        return [n for _, n in out if n]
    G["gate"] = [{"who": w, "idea": i, "goals": at("gate " + w, g)} for w, i, g in rows("gate.txt")]
    G["forces"] = [{"problem": p, "bites": at("force " + p, b), "theories": at("force " + p, t)} for p, b, t in rows("forces.txt")]
    G["worlds"], G["functors"] = {}, []
    for row in rows("worlds.txt"):
        if row[0].startswith("* "):
            G["worlds"][row[0][2:]] = {"what": row[1], "home": row[2]}
            if row[2] not in Q:
                lost.append(("world " + row[0], row[2]))
        else:
            a, b = row[0].split(" > ")
            lost.extend(("functor " + row[0], x) for x in (a, b) if x not in G["worlds"])
            G["functors"].append({"from": a, "to": b, "what": row[1], "kind": row[2], "at": at("functor " + row[0], row[3])})
    old = yaml.safe_load((HERE.parent / "levels/arcs.yaml").read_text())["arcs"]
    new = yaml.safe_load((HERE / "source/echoes.yaml").read_text())["arcs"]
    G["echoes"] = [dict(a, new=a in new, steps=[next(iter(s.items())) for s in a["steps"]]) for a in old + new]
    lost.extend(("echo " + a["id"], i) for a in G["echoes"] for i, _ in a["steps"] if i not in Q)
    G["leads"] = []
    for ab, question in [*rows("leads.txt"), *rows("leads-out.txt")]:
        a, b = (at("lead " + ab, x) for x in ab.split(" > "))
        if a and b:
            G["leads"].append({"from": a[0], "to": b[0], "question": question, "live": False})
    G["quests"] = []
    for row in (HERE / "source/quests.txt").read_text().split("\n"):
        if row.startswith("! "):
            i, title, kind, whose = row[2:].split(" | ")
            G["quests"].append({"id": i, "title": title, "kind": kind, "whose": whose, "have": [], "via": []})
        elif row.startswith("have"):
            for x in row.split()[1:]:
                G["quests"][-1]["have"] += Q[x]["readings"] if x in Q else at("quest " + i, x)
        elif row.startswith("via "):
            G["quests"][-1]["via"] = at("quest " + i, row[4:])
    return G, lost


def walk_quest(q, R, leads=()):
    """For each stop: readings still to read before it, and whether the stop before it is a need or leads here by a question."""
    doors = {(x["from"], x["to"]) for x in leads}
    have, out, last = set(closure(q["have"], R)), [], None
    for n in q["via"]:
        new = closure([n], R, have)
        out.append((n, len(new - {n}), last is None or last in closure([n], R) or n in closure([last], R) or (last, n) in doors or R[last]["inquiry"] == R[n]["inquiry"]))
        have |= new | {n}
        last = n
    return out


def everything(doors=True):
    R, Q, S, T, plan = live()
    faults = source(R, Q, S, T)
    lost, blunt = resolve(R, Q)
    bad, added = use_held(R)
    bad += live_needs(R, Q)
    if doors:
        bad += second_doors(R, Q) + last_parts(R, Q)
    for r in R.values():  # of several ways the cheapest stands first
        for ways in r["needs"]:
            if len(ways) > 1:
                ways.sort(key=lambda w: len(closure([w], R)))
    G, more = tables(Q)
    known = {(x["from"], x["to"]) for x in G["leads"]}
    G["leads"] += [{"from": n, "to": m, "question": w, "live": True} for n, r in R.items() for m, w in r.get("leads", {}).items()
                   if m in R and (n, m) not in known]
    return R, Q, S, T, plan, faults + bad, lost + more, blunt, G


def defects(R, Q, G, faults, lost, blunt):
    """Everything that is still wrong, by kind. The loop ends when nothing is left."""
    used = collections.Counter(R[w]["inquiry"] for n, r in R.items() for ways in r["needs"] for w in ways if R[w]["inquiry"] != r["inquiry"])
    seen = {i for a in G["echoes"] for i, _ in a["steps"]} | {w["home"] for w in G["worlds"].values()}
    seen |= {R[n]["inquiry"] for k in ("gate",) for g in G[k] for n in g["goals"]}
    seen |= {R[n]["inquiry"] for f in G["forces"] for n in f["bites"] + f["theories"]}
    seen |= {R[n]["inquiry"] for f in G["functors"] for n in f["at"]} | {R[n]["inquiry"] for f in G["quests"] for n in f["via"]}
    seen |= {R[x["to"]]["inquiry"] for x in G["leads"]}
    steps = [(R[x["from"]]["inquiry"], R[x["to"]]["inquiry"]) for x in G["leads"]]
    out, into = {a for a, b in steps if a != b}, {b for a, b in steps if a != b}
    return {
        "twin or unreadable": faults, "lost": lost, "blunt": blunt,
        "hollow": [i for i, q in Q.items() if not q["readings"]],
        "circle": L.circle({n: [w for ways in r["needs"] for w in ways] for n, r in R.items()}) or [],
        "no door": [i for i, q in Q.items() if q["new"] and not used[i] and i not in seen],
        "broken step": [(q["id"], a) for q in G["quests"] for a, _, ok in walk_quest(q, R, G["leads"]) if not ok],
        "steep step": [(q["id"], n, k) for q in G["quests"] for n, k, _ in walk_quest(q, R)[1:] if k > 30],
        "opens before it can be read": [(x["from"], x["to"]) for x in G["leads"] if not x["live"] and x["to"] in closure([x["from"]], R)],
        "no way out": [i for i, q in Q.items() if q["readings"] and q["tree"] != "physics" and i not in out],
        "no way in": [i for i, q in Q.items() if q["readings"] and q["tree"] != "physics" and i not in into],
        "dear entrance": entrances(R, Q),
        "not priced": [n for n, r in R.items() if r.get("unpriced") and r["tree"] != "physics"],
        "worlds apart": islands(G),
        "gap": [g["who"] for g in G["gate"] if not g["goals"]],
    }


def entrances(R, Q, limit=45):
    """Live inquiries of mathematics in which even the cheapest page asks for more than `limit` others, and the need that costs most."""
    out = []
    for i, q in Q.items():
        if q["new"] or not q["readings"] or q["tree"] == "physics":
            continue
        k, n = min((len(closure([n], R)) - 1, n) for n in q["readings"])
        if k > limit:
            cost = {w[0]: k - len(closure([v[0] for v in R[n]["needs"] if v is not w], R)) for w in R[n]["needs"]}
            out.append((short(n, Q), k, *[f"{short(w, Q)} +{c}" for w, c in sorted(cost.items(), key=lambda x: -x[1])[:2]]))
    return out


def islands(G):
    """Groups of worlds that no functor joins. One group is right."""
    near = collections.defaultdict(set)
    for f in G["functors"]:
        near[f["from"]].add(f["to"])
        near[f["to"]].add(f["from"])
    left, out = set(G["worlds"]), []
    while left:
        todo, part = [next(iter(left))], set()
        while todo:
            w = todo.pop()
            if w not in part:
                part.add(w)
                todo += near[w]
        left -= part
        out.append(sorted(part))
    return sorted(out, key=len)[:-1]


def short(n, Q):
    i = n.split("/")[0]
    return f"{i}.{Q[i]['readings'].index(n) + 1}"


def ask(R, Q, G, words):
    """find WORD ... : readings whose question or usual names hold all words. walk A.N B.N ... : the road through these stops."""
    if words[0] == "find":
        for n, r in R.items():
            text = " ".join([r["question"], Q[r["inquiry"]]["question"], Q[r["inquiry"]]["usual"], " ".join(r["states"]), " ".join(r["atoms"])]).lower()
            if all(w.lower() in text for w in words[1:]):
                print(short(n, Q), "|", r["question"], "| new" if r["new"] else "")
        return
    via = [place(x, Q) for x in words[1:]]
    assert all(via), f"names nothing: {[x for x, n in zip(words[1:], via) if not n]}"
    for n, k, ok in walk_quest({"have": [], "via": via}, R, G["leads"]):
        print(f"{short(n, Q)} | {R[n]['question']} | {"at least " if unpriced([n], R) else ""}{k} readings before it that the road has not passed | {'linked' if ok else 'NO LINK from the stop before'}")
        for x in R[n].get("late", []):
            print(f"    its last part ({', '.join(x['for'])}) also asks for {short(x['to'], Q)}: {len(closure([x['to']], R, closure([n], R)))} more")


if __name__ == "__main__":
    if sys.argv[1:]:
        R, Q, *_, G = everything()
        ask(R, Q, G, sys.argv[1:])
        raise SystemExit
    R, Q, S, T, plan, faults, lost, blunt, G = everything()
    new = [q for q in Q.values() if q["new"]]
    nr = [r for r in R.values() if r["new"]]
    print(len(new), "inquiries", len(nr), "readings", sum(len(r["states"]) for r in nr), "statements", sum(s["new"] for s in S.values()), "treatises")
    for k, v in defects(R, Q, G, faults, lost, blunt).items():
        print(f"{k}: {len(v)}", v if v else "")
    print("gate: before", sum(all(not R[n]["new"] for n in g["goals"]) for g in G["gate"]), "of", len(G["gate"]),
          "whole;", sum(len({R[n]["new"] for n in g["goals"]}) == 2 for g in G["gate"]), "in part")
    for g in G["gate"]:
        print(f"  {g['who']}: {len(closure(g['goals'], R))} readings,", "missing before:", " ".join(n for n in g["goals"] if R[n]["new"]) or "nothing")
    for q in G["quests"]:
        print(q["id"], [(n, k, ok) for n, k, ok in walk_quest(q, R, G["leads"])])
