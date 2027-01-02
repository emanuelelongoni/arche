"""Tests for the entries of docs/commissions/trust-2026-12/11-hard-questions.md.

Finite cases, checked completely. They are tests, not proofs of the general statements.
Run: python3 library/evidence/replays/hard-questions-on-trust.py
"""
import json, random
from collections import Counter
from itertools import combinations, product
from pathlib import Path

out = {}

# --- comb.corridors: rooms, doors, pieces -----------------------------------
def graph(edges):
    adj = {}
    for x, y in edges:
        adj.setdefault(x, []).append(y); adj.setdefault(y, []).append(x)
    return adj

def hamilton(adj, u):
    found, n = [], len(adj)
    def go(p, seen):
        if len(p) == n:
            if u in adj[p[-1]] and p[1] < p[-1]: found.append(tuple(p))
            return
        for y in adj[p[-1]]:
            if y not in seen: go(p + [y], seen | {y})
    go([u], {u})
    return found

def crossings(adj, a, b):
    found = []
    def go(p):
        if p[-1] == b:
            if len(p) == len(adj): found.append("".join(p))
            return
        for y in adj[p[-1]]:
            if y not in p: go(p + [y])
    go([a])
    return found

def piece(n, tag=""):
    """Edges and ports of K_n."""
    if n == 0: return [], [tag + "k"] * 3
    E, ports = piece(n - 1, tag + "'")
    E = E + [(tag + x, tag + y) for x, y in ("AB", "AD", "BE", "CD", "CF", "EF")]
    E += [(tag + x, p) for x, p in zip("DEF", ports)]
    return E, [tag + x for x in "ABC"]

def net(n):
    E, (a, b, c) = piece(n)
    return graph(E + [("u", a), ("w", b), ("z", c), ("u", "w"), ("w", "z"), ("u", "z")]), a

def walk(adj, room, u):
    """Walk from a room with one door to the next one; returns all rooms."""
    rooms, back = [tuple(room)], None
    while True:
        p = rooms[-1]
        doors = [x for x in adj[p[-1]] if x != p[-2] and x != u and x != back]
        if not doors or (len(rooms) > 1 and u in adj[p[-1]]): return rooms
        assert len(doors) == 1
        x = doors[0]; i = p.index(x)
        rooms.append(p[:i + 1] + p[i + 1:][::-1]); back = x

K1 = graph([(x.strip("'"), y.strip("'")) for x, y in piece(1)[0]])
assert [crossings(K1, *q) for q in ("AB", "AC", "BC")] == [["ADCFkEB"], ["ABEFkDC"], ["BADkEFC"]]
steps = []
for n in range(5):
    adj, a = net(n)
    assert len(adj) == 6 * n + 4 and all(len(set(l)) == 3 for l in adj.values())
    H = hamilton(adj, "u")
    assert len(H) == 3
    R = [r for h in H for r in (h, h[:1] + h[1:][::-1]) if r[1] == a]
    assert len(R) == 2
    W = walk(adj, R[0], "u")
    assert W[-1] == R[1] and len(set(W)) == len(W) and len(W) - 1 >= 2 ** n
    steps.append(len(W) - 1)
    if n == 1: ten = ["".join(r).replace("'", "") for r in W]
assert steps == [1, 10, 34, 99, 275]
assert {ten[0], ten[-1]} == {"uADCFkEBwz", "uABEFkDCzw"}
out["comb.corridors.long"] = {"steps": steps}

random.seed(1)
def cubic(n):
    while True:
        pts = [v for v in range(n) for _ in range(3)]; random.shuffle(pts)
        E = {tuple(sorted(e)) for e in zip(pts[::2], pts[1::2])}
        if len(E) == 3 * n // 2 and all(x != y for x, y in E): return graph(E)
seen = 0
for _ in range(150):
    adj = cubic(random.choice([6, 8, 10]))
    for v in adj[0]:
        R = [r for h in hamilton(adj, 0) for r in (h, h[:1] + h[1:][::-1]) if r[1] == v]
        assert len(R) % 2 == 0
        for r in R:
            assert walk(adj, r, 0)[-1] in R and walk(adj, r, 0)[-1] != r; seen += 1
out["comb.corridors.second-cycle"] = {"walks in random graphs": seen}

# --- logic.complexity.three-sides -------------------------------------------
def three_sides(n, clauses):
    m = len(clauses); T = []
    for i in range(n):
        for j in range(m):
            T.append((("-", i, j), ("a", i, j), ("b", i, j)))
            T.append((("+", i, j), ("a", i, (j + 1) % m), ("b", i, j)))
    for j, c in enumerate(clauses):
        for i, s in c: T.append(((s, i, j), ("s", j), ("s'", j)))
    for t in product("+-", range(n), range(m)):
        for l in range((n - 1) * m): T.append((t, ("g", l), ("g'", l)))
    return T

def matched(T, size):
    by = {}
    for t in T:
        for e in t: by.setdefault(e, []).append(t)
    if len(by) < 3 * size: return False
    def go(used):
        free = [e for e in by if e not in used]
        if not free: return True
        opts = min(([t for t in by[e] if not used & set(t)] for e in free), key=len)
        return any(go(used | set(t)) for t in opts)
    return go(frozenset())

tested = Counter()
for _ in range(160):
    n, m = random.choice([(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 2)])
    lits = [(i, s) for i in range(n) for s in "+-"]
    cl = [random.sample(lits, random.randint(1, min(3, len(lits)))) for _ in range(m)]
    sat = any(all(any(v[i] == s for i, s in c) for c in cl) for v in product("+-", repeat=n))
    T = three_sides(n, cl)
    assert matched(T, 2 * n * m) == sat; tested[sat] += 1
out["logic.complexity.three-sides"] = {"can be made true": tested[True], "cannot": tested[False]}

# --- prob.sharing -----------------------------------------------------------
def subsets(P): return [frozenset(c) for r in range(len(P) + 1) for c in combinations(sorted(P), r)]

def independent(method, B):
    """The shares of B have the same distribution for each secret."""
    dist = {}
    for s, X in method: dist.setdefault(s, Counter())[tuple(X[p] for p in sorted(B))] += 1
    return len({frozenset(c.items()) for c in dist.values()}) == 1

def determined(method, B):
    d = {}
    for s, X in method: d.setdefault(tuple(X[p] for p in sorted(B)), set()).add(s)
    return all(len(v) == 1 for v in d.values())

def smallest(rule): return [A for A in rule if not any(B < A for B in rule)]

rules = 0
P = "abcd"
for gens in ([("a", "b"), ("b", "c"), ("c", "d")], [("a", "b"), ("a", "c", "d")], [("a",), ("b", "c")],
             [("a", "b", "c"), ("d", "a"), ("d", "b")], [("a", "b", "c", "d")]):
    rule = [A for A in subsets(P) if any(set(g) <= A for g in gens)]
    small = smallest(rule); q = 2
    method = []
    for s in range(q):
        parts = [[k for k in product(range(q), repeat=len(A)) if sum(k) % q == s] for A in small]
        for choice in product(*parts):
            X = {p: () for p in P}
            for A, k in zip(small, choice):
                for p, v in zip(sorted(A), k): X[p] += (v,)
            method.append((s, X))
    assert all(determined(method, A) if A in rule else independent(method, A) for A in subsets(P)); rules += 1
out["prob.sharing.every-rule"] = {"rules for four people": rules}

rule = [A for A in subsets(P) if any(set(g) <= A for g in ("ab", "bc", "cd"))]
method = [(s, {"a": r, "b": ((r + s) % 2, t), "c": (t + s) % 2, "d": t}) for s, r, t in product((0, 1), repeat=3)]
assert all(determined(method, A) if A in rule else independent(method, A) for A in subsets(P))
out["prob.sharing.false-equal-length"] = "the method for four in a row is correct"

for k in (1, 2, 3, 4):
    A = [f"a{i}" for i in range(k)]; m = 2 ** k - 1
    S = sorted(subsets(A), key=lambda s: -len(s)); B = [f"b{i}" for i in range(1, m + 1)]
    U = [S[j] | set(B[:j]) for j in range(m + 1)]
    ok = lambda G: any(u <= G for u in U)
    assert S[0] == set(A) and S[m] == set() and all(U) and ok(frozenset(A))
    for i in range(1, m + 1):
        assert ok(S[i] | set(B[:i])) and not ok(S[i] | set(B[:i - 1]))
from math import log2
for n in range(2, 100000):
    k = 1
    while k + 1 + 2 ** (k + 1) - 1 <= n: k += 1
    assert (2 ** k - 1) / k >= n / (4 * log2(n))
out["prob.sharing.long-shares"] = {"k": [1, 2, 3, 4], "n up to": 99999}

# --- logic.complexity.false-cheap-products ----------------------------------
for n in range(12):
    N, A, count = n, 2, 2
    while True:
        count += 1
        if N == 0: break
        A, N = A * A, max(N - 1, 0); count += 3
    count += 1
    assert count == 4 * n + 4 and A.bit_length() == 2 ** n + 1
out["logic.complexity.false-cheap-products"] = {"n up to": 11}

print(json.dumps(out, indent=1, ensure_ascii=False))
