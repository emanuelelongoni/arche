#!/usr/bin/env python3
"""Measure the shape of the library: questions from docs/proposals/shape, asked of the atoms and of the plan.

    python3 tools/shape.py                 # all measures, one line each
    python3 tools/shape.py routes          # statements whose proofs need different things, the widest first
    python3 tools/shape.py uncompared      # statements with several proofs that no comparison mentions
    python3 tools/shape.py circles         # links between readings that the plan leaves out to avoid a circle
    python3 tools/shape.py conventions     # atoms that use one convention and require an atom with the other
    python3 tools/shape.py transport       # likenesses across subjects: which carry their needs along, which do not
    python3 tools/shape.py elsewhere       # readings with more links to another tree than to their own

Everything follows the links that were written down (`requires`, `proves`, `relations`). A missing link is not
seen, so a small number may mean a thin record. It reports and never fails: nothing here is a rule.
"""
import collections
import re
import sys

import levels

# One entry for each convention on which two atoms can disagree: name -> {variant: pattern in the body}.
CONVENTIONS = {"commutator": {
    "x^-1 y^-1 x y": r"\[\s*(\w)\s*,\s*(\w)\s*\]\s*:?=\s*\1\^\{-1\}\s*\2\^\{-1\}\s*\1\s*\2",
    "x y x^-1 y^-1": r"\[\s*(\w)\s*,\s*(\w)\s*\]\s*:?=\s*\1\s*\2\s*\1\^\{-1\}\s*\2\^\{-1\}"}}
LIKE = {"same-idea-as", "equivalent-to", "generalises", "specialises"}


def load(root=levels.ROOT):
    found = (levels.read(f) for f in (root / "library/atoms").glob("*/*.yaml"))
    return {a["id"]: a for a in found}


def required(atom):
    return [r["atom"] for r in atom.get("requires", [])]


def by_statement(atoms):
    out = collections.defaultdict(list)
    for i, a in atoms.items():
        if a["kind"] == "proof":
            out[a["proves"]].append(i)
    return {s: sorted(p) for s, p in out.items()}


def subject(i):
    return i.removeprefix("x.").split(".")[0]


def grounded(atoms, proofs, choose=any):
    """What can be reached from nothing. An atom needs all it requires and, if it has proofs, any (or all) of them."""
    known, grew = set(), True

    def held(r, me):
        return r == me or r in known or r not in atoms or atoms[r].get("proves") in known

    while grew:
        grew = False
        for i, a in atoms.items():
            if i in known or a["kind"] == "proof" or not all(held(r, i) for r in required(a)):
                continue
            if i in proofs and not choose(all(held(r, i) for r in required(atoms[p])) for p in proofs[i]):
                continue
            known.add(i)
            grew = True
    return known


def unavoidable(atoms, proofs):
    """atom -> the set (as bits) of atoms that every way to it passes through; and the bit of each atom.

    For a statement that is what all its proofs share. For one proof it is what this proof cannot do without.
    """
    bit = {i: 1 << n for n, i in enumerate(atoms)}
    everything = (1 << len(atoms)) - 1
    out, changed = dict.fromkeys(atoms, everything), True
    while changed:
        changed = False
        for i, a in atoms.items():
            v = bit[i]
            for r in required(a):
                if r in out and r not in (i, a.get("proves")):
                    v |= out[r]
            if i in proofs:
                shared = everything
                for p in proofs[i]:
                    shared &= out[p]
                v |= shared
            if v != out[i]:
                out[i], changed = v, True
    return out, bit


def routes(atoms, proofs):
    """(statement, {proof: number of statements it cannot avoid}, two proofs each need what the other does not)."""
    sure, bit = unavoidable(atoms, proofs)
    statements = sum(b for i, b in bit.items() if atoms[i]["kind"] == "statement")
    solid, out = grounded(atoms, proofs), []
    for s, ps in proofs.items():
        if len(ps) < 2 or s not in solid or not all(required(atoms[p]) for p in ps):
            continue
        sets = [sure[p] & statements & ~bit[s] for p in ps]
        apart = any(x & ~y and y & ~x for x in sets for y in sets)
        out.append((s, {p: v.bit_count() for p, v in zip(ps, sets)}, apart))
    return sorted(out, key=lambda e: (min(e[1].values()) - max(e[1].values()), e[0]))


def uncompared(atoms, proofs):
    """Statements with several proofs, of which no comparison names two, or carries the statement's own name."""
    texts = [(i, set(a["references"]) | set(a.get("compares", []))) for i, a in atoms.items() if a["kind"] == "comparison"]
    return sorted(s for s, ps in proofs.items() if len(ps) > 1
                  and not any(i.startswith(s + ".") or len(names & set(ps)) > 1 for i, names in texts))


def conventions(atoms):
    """name -> (variant -> atoms, [(atom, atom it requires that uses another variant)])."""
    out = {}
    for name, variants in CONVENTIONS.items():
        uses = {v: {i for i, a in atoms.items() if re.search(p, a["body"])} for v, p in variants.items()}
        of = {i: v for v, ids in uses.items() for i in ids}
        out[name] = uses, sorted((i, r) for i in of for r in set(required(atoms[i])) if r in of and of[r] != of[i])
    return out


def transport(atoms, proofs):
    """[(a, b, need of a, images of it in the subject of b, whether b needs one of them)] for a "same-idea-as" b."""
    near, needs = collections.defaultdict(set), {}
    pairs = set()
    for i, a in atoms.items():
        needs[i] = set(required(a)).union(*(required(atoms[p]) for p in proofs.get(i, [])))
        for r in a.get("relations", []):
            if r["relation"] in LIKE:
                near[i].add(r["target"])
                near[r["target"]].add(i)
            if r["relation"] == "same-idea-as" and subject(i) != subject(r["target"]):
                pairs.add((i, r["target"]))
    out = []
    for a, b in sorted(pairs):
        for u in sorted(needs[a]):
            images = sorted(v for v in near[u] if subject(v) == subject(b))
            if images:
                out.append((a, b, u, images, bool(set(images) & needs.get(b, set()))))
    return out


def avoidable(trees, library, left):
    """The links in `left` that vanish if each statement behind them is given another of its proofs."""
    links, _ = levels.trace(trees, library)
    cites = collections.defaultdict(list)
    for kind, proves, cited in library.values():
        if kind == "proof":
            cites[proves].append(cited)
    out = set()
    for me, h in left:
        away = {a for _, a in links[me][h]}
        if all(any(not c & away for c in cites[s]) for s in {s for s, _ in links[me][h]}):
            out.add((me, h))
    return out


def elsewhere(trees, needs):
    """(links, links between trees, [(reading, its tree, tree it is most linked to, links there, links at home)])."""
    tree = {levels.name(q, r): t["id"] for t, _, q in levels.walk(trees) for r in q["readings"]}
    links = [(a, b) for a, to in needs.items() for b in to]
    near = collections.defaultdict(collections.Counter)
    for a, b in links:
        near[a][tree[b]] += 1
        near[b][tree[a]] += 1
    out = []
    for r, c in sorted(near.items()):
        top, n = c.most_common(1)[0]
        if sum(c.values()) > 3 and top != tree[r] and n > 2 * c[tree[r]]:
            out.append((r, tree[r], top, n, c[tree[r]]))
    return links, sum(tree[a] != tree[b] for a, b in links), out


def main(argv):
    sys.stdout.reconfigure(errors="replace")
    what = argv[1] if len(argv) > 1 else None
    if what not in {None, "routes", "uncompared", "circles", "conventions", "transport", "elsewhere"}:
        print(__doc__)
        return 2
    atoms = load()
    proofs = by_statement(atoms)
    if what is None:
        several = sum(len(p) > 1 for p in proofs.values())
        print(f"{len(atoms)} atoms, {len(proofs)} proved, {several} with several proofs")
        for word, choose in (("any one proof", any), ("every proof", all)):
            left = sum(a["kind"] != "proof" for a in atoms.values()) - len(grounded(atoms, proofs, choose))
            print(f"grounded: {left} atoms are not reached from nothing if a statement needs {word}")
    if what in (None, "routes"):
        found = routes(atoms, proofs)
        print(f"routes: {len(found)} statements where every proof lists its needs; in {sum(e[2] for e in found)} two proofs "
              "each need a statement that the other does not")
        for s, counts, apart in found if what else []:
            print(f"  {s}{' (apart)' if apart else ''}: " + ", ".join(f"{p.rsplit('.', 1)[-1]} {n}" for p, n in counts.items()))
    if what in (None, "uncompared"):
        found = uncompared(atoms, proofs)
        print(f"uncompared: {len(found)} statements have several proofs and no comparison")
        print("".join(f"  {s}\n" for s in found) if what else "", end="")
    if what in (None, "conventions"):
        for name, (uses, clashes) in conventions(atoms).items():
            print(f"conventions: {name}: " + ", ".join(f"{len(i)} atoms write {v}" for v, i in uses.items())
                  + f"; {len(clashes)} times an atom requires one with the other convention")
            for a, b in clashes if what else []:
                print(f"  {a} requires {b}")
    if what in (None, "transport"):
        found = transport(atoms, proofs)
        print(f"transport: {len(found)} needs have a counterpart across a likeness, {sum(e[4] for e in found)} are needed there too")
        for a, b, u, images, kept in found if what else []:
            print(f"  {'kept' if kept else 'open'}: {a} is like {b}; {u} becomes {' or '.join(images)}")
    if what in (None, "circles", "elsewhere"):
        trees, plan = levels.load()
        if what != "elsewhere":
            library = levels.atoms()
            _, left = levels.order(trees, library)
            other = avoidable(trees, library, left)
            print(f"circles: {len(left)} links between readings are left out because they close a circle; "
                  f"{len(other)} of them vanish if other recorded proofs are chosen")
            for a, b in left if what else []:
                print(f"  {a} needs {b}{' (unless another proof is chosen)' if (a, b) in other else ''}")
        if what != "circles":
            links, cross, found = elsewhere(trees, levels.needs(trees, plan))
            print(f"elsewhere: {cross} of {len(links)} links join two trees; {len(found)} readings lean to another tree than their own")
            for r, home, top, n, m in found if what else []:
                print(f"  {r}: in {home}, {n} links to {top}, {m} at home")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
