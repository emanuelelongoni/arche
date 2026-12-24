#!/usr/bin/env python3
"""Checks the keys of the drills by a second computation that shares no code with them.

    python3 docs/proposals/mastery/prototype/check.py        (needs node; a second or two)

Every family that makes its own numbers is sampled, its question is read as a reader would read it,
and the answer is found by brute force. The examples named in the written true-or-false items are
computed too. The wording of those items, and the two proofs, are for a mathematical reviewer.
"""
import itertools as it, json, math, os, re, subprocess
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
DUMP = "const D=require('./drills.js'),o=[];for(const s in D.sets)for(const f in D.sets[s])for(let i=0;i<250;i++)o.push({s,f,...D.sets[s][f].make()});console.log(JSON.stringify(o))"
drills = json.loads(subprocess.run(["node", "-e", DUMP], cwd=HERE, capture_output=True, text=True, check=True).stdout)

def mul(a, b): return tuple(a[x] for x in b)
def inv(a): return tuple(sorted(range(len(a)), key=lambda i: a[i]))
def gen(gs):
    n = len(gs[0]); S = {tuple(range(n))}; todo = list(S)
    while todo:
        x = todo.pop()
        for g in gs:
            y = mul(g, x)
            if y not in S: S.add(y); todo.append(y)
    return S
def perm(tex, n):
    p = list(range(n))
    for c in re.findall(r"\(([\d\s\\,]+)\)", tex):
        v = [int(x) - 1 for x in re.findall(r"\d+", c)]
        for i, x in enumerate(v): p[x] = v[(i + 1) % len(v)]
    return tuple(p)
Sym = lambda n: set(it.permutations(range(n)))
even = lambda p: sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2 == 0
dih = lambda n: gen([tuple((i + 1) % n for i in range(n)), tuple(-i % n for i in range(n))])
GR = {"S_3": (Sym(3), 3), "D_4": (dih(4), 4), "A_4": ({p for p in Sym(4) if even(p)}, 4), "S_4": (Sym(4), 4)}
listed = lambda tex, n: [perm(x, n) for x in re.split(r",\\ ", re.search(r"\\\{(.*?)\\\}", tex).group(1))]
normal = lambda G, H: all(mul(mul(g, h), inv(g)) in H for g in G for h in H)
def subgroups(G): return {frozenset(gen([a, b])) for a in G for b in G}
def classes(G): return {frozenset(mul(mul(g, h), inv(g)) for g in G) for h in G}

# The rotations of a solid, found from the coordinates of its corners.
phi = (1 + 5 ** .5) / 2
corners = {"cube": list(it.product((-1, 1), repeat=3)), "regular tetrahedron": [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]}
corners["regular dodecahedron"] = corners["cube"] + [t for a in (-1, 1) for b in (-1, 1) for t in ((0, a / phi, b * phi), (a / phi, b * phi, 0), (a * phi, 0, b / phi))]
def solid(name):
    V = corners[name]; dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    det = lambda a, b, c: a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
    d2 = lambda a, b: round(sum((x - y) ** 2 for x, y in zip(a, b)), 6)
    m = min(d2(V[0], v) for v in V[1:]); n = len(V)
    B = next(t for t in it.combinations(range(n), 3) if abs(det(*[V[i] for i in t])) > 1e-6)
    dB = det(*[V[i] for i in B]); rots = []
    prof = lambda t: {tuple(round(dot(V[i], V[b]), 6) for b in t): i for i in range(n)}
    base = prof(B)
    for t in it.permutations(range(n), 3):
        if abs(det(*[V[i] for i in t]) - dB) < 1e-6:
            q = prof(t)
            if set(q) == set(base):
                p = [0] * n
                for k in base: p[base[k]] = q[k]
                rots.append(tuple(p))
    edges = [frozenset(e) for e in it.combinations(range(n), 2) if d2(V[e[0]], V[e[1]]) == m]
    faces = set()
    for a, b, c in it.combinations(range(n), 3):
        for s in (1, -1):
            nrm = [s * ((V[b][(i+1)%3]-V[a][(i+1)%3])*(V[c][(i+2)%3]-V[a][(i+2)%3]) - (V[b][(i+2)%3]-V[a][(i+2)%3])*(V[c][(i+1)%3]-V[a][(i+1)%3])) for i in range(3)]
            top = max(dot(nrm, v) for v in V)
            if abs(top - dot(nrm, V[a])) < 1e-6: faces.add(frozenset(i for i in range(n) if abs(dot(nrm, V[i]) - top) < 1e-6))
    diag = [frozenset((i, j)) for i, j in it.combinations(range(n), 2) if all(abs(x + y) < 1e-6 for x, y in zip(V[i], V[j]))]
    return rots, {"corner": [frozenset([i]) for i in range(n)], "edge": edges, "face": sorted(faces, key=sorted), "long diagonal": diag}
SOLID = {k: solid(k) for k in corners}
def stays(name, what):
    R, P = SOLID[name]; x = P[what][0]
    return len(R), len(P[what]), sum(frozenset(g[i] for i in x) == x for g in R)

memo = {}
def sym_stab(n, kind, k=2):
    if (n, kind, k) not in memo:
        tr = tuple([1, 0] + list(range(2, n))); full = tuple((i + 1) % n for i in range(n))
        t = {"set": lambda p: set(p[:k]) == set(range(k)), "pair": lambda p: p[0] == 0 and p[1] == 1, "transp": lambda p: {p[0], p[1]} == {0, 1}, "cycle": lambda p: mul(p, full) == mul(full, p)}[kind]
        memo[n, kind, k] = sum(map(t, it.permutations(range(n))))
    return memo[n, kind, k]
def size(q):
    m = lambda r: re.search(r, q)
    if m("subsets"): return sym_stab(int(m(r"S_\{(\d)\}")[1]), "set", int(m(r"with (\d) elements")[1]))
    if m("ordered pairs"): return sym_stab(int(m(r"S_\{(\d)\}")[1]), "pair")
    if m("conjugation"): return sym_stab(int(m(r"S_\{(\d)\}")[1]), "transp")
    if m("polygon"):
        n = int(m(r"with (\d+) sides")[1]); D = dih(n) if n > 2 else None
        return sum({p[0], p[n // 2]} == {0, n // 2} for p in D) if m("diagonals") else sum(p[0] == 0 for p in D)
    name = m("A (.*?) has")[1]; return stays(name, m("fix one (.*?)\\?")[1])[2]
def reach(sizes, t):
    S = {0}
    for _ in range(t): S |= {s + d for s in S for d in sizes if s + d <= t}
    return t in S
colour = {}
def cubes(k):
    if k not in colour:
        R, P = SOLID["cube"]; F = P["face"]; act = [[F.index(frozenset(g[i] for i in f)) for f in F] for g in R]
        colour[k] = len({min(tuple(c[a[i]] for i in range(6)) for a in act) for c in it.product(range(k), repeat=6)})
    return colour[k]
def above(q):
    n = [int(x) for x in re.findall(r"\d+", q)]
    if "Two subgroups" in q: h, k, i = n[:3]; assert h % i == k % i == 0; return len({(x[0] + y[0]) % i * 10000 + x[1] * 100 + y[1] for x in it.product(range(i), range(h // i)) for y in it.product(range(i), range(k // i))})
    if "Beads" in q: k, p = n[:2]; return len({min(c[r:] + c[:r] for r in range(p)) for c in it.product(range(k), repeat=p)})
    if "turning it can bring" in q: N, m, s = stays(re.match("A (.*?) has", q)[1], re.search(r"is a given (.*?) where", q)[1]); assert [m, N] == n[:2]; return s
    if "commute with the cycle" in q: return sym_stab(n[1], "cycle")
    if "commute with $(1" in q: return sym_stab(n[1], "transp")
    if "different sets $gH$" in q: h, N = n[:2]; return len({frozenset((g + N // h * i) % N for i in range(h)) for g in range(N)})
    if "faces of a cube" in q: return cubes(n[0])
    return None

seen, bad = {}, []
for d in drills:
    f, q, key = d["f"], d["q"], d.get("key"); ok = None
    if f == "size": ok = size(q) == key
    elif f == "possible": n, m = map(int, re.findall(r"\$(\d+)\$", q)); ok = (key == 0) == (Fraction(n, m).denominator == 1)
    elif f == "fixed": n, t = map(int, re.findall(r"\$(\d+)\$", q)); ok = (key == 1) == reach([x for x in range(2, n + 1) if n % x == 0], t)
    elif f == "fibre":
        G, n = GR[re.search(r"\$([SDA]_\d)\$", q)[1]]; x, y = map(int, re.search(r"carries \$(\d)\$ to \$(\d)\$", q).groups()); E = [perm(o, n) for o in d["opts"]]
        ok = set(E) == G and key == [i for i, g in enumerate(E) if g[x - 1] == y - 1]
    elif f == "is": G, n = GR[re.search(r"\$([SDA]_\d)\$", q)[1]]; H = set(listed(q, n)); ok = H == gen(list(H)) and (key == 0) == normal(G, H)
    elif f == "breaks":
        G, n = GR[re.search(r"\$([SDA]_\d)\$", q)[1]]; H = set(listed(q, n)); h, g = d["H"][key[0]], d["el"][key[1]]
        ok = {tuple(x) for x in d["el"]} == G and {tuple(x) for x in d["H"]} == H and mul(mul(g, h), inv(g)) not in H
    elif f == "right":
        G, n = GR[re.search(r"\$([SDA]_\d)\$", q)[1]]; H = listed(q, n); g = perm(re.search(r"\$g=\$ \$(.*?)\$", q)[1], n); E = [perm(o, n) for o in d["opts"]]
        ok = set(E) == G and {E[i] for i in key} == {mul(h, g) for h in H} and set(listed(re.search(r"gH=\$ (.*?) Mark", q)[1], n)) == {mul(g, h) for h in H}
    elif f == "sizes":
        tx = re.search(r"classes of \$(._\d)\$", q)[1]; G = {**{k: v[0] for k, v in GR.items()}, "A_5": {p for p in Sym(5) if even(p)}, "D_5": dih(5)}[tx]; C = [len(c) for c in classes(G)]; N = len(G)
        S = {1 + sum(c) for r in range(len(C)) for c in it.combinations(sorted(C)[1:], r)}; ok = sorted(C) == sorted(map(int, re.findall(r"\d+", q.split("have")[1].split("elements")[0]))) and {int(d["opts"][i].strip("$")) for i in key} == {s for s in S if N % s == 0}
    elif f == "choose": ok = above(q) == key
    if ok is not None:
        seen.setdefault(f, set()).add(q)
        if not ok: bad.append((f, q, key))

# The examples that the written items rest on.
S3, D4, A4, S4 = (GR[k][0] for k in ("S_3", "D_4", "A_4", "S_4")); p3, p4 = (lambda t: perm(t, 3)), (lambda t: perm(t, 4)); e3, e4 = p3(""), p4("")
A3, T3, K = gen([p3("(1 2 3)")]), {e3, p3("(1 2)")}, {e4, p4("(1 3)")}; V = {e4, p4("(1 3)"), p4("(2 4)"), p4("(1 3)(2 4)")}
Q = {(s, u) for s in (1, -1) for u in "1ijk"}; T = {"ij": (1, "k"), "jk": (1, "i"), "ki": (1, "j"), "ji": (-1, "k"), "kj": (-1, "i"), "ik": (-1, "j")}
def qm(a, b):
    s = a[0] * b[0]
    if "1" in (a[1], b[1]): return (s, a[1] if b[1] == "1" else b[1])
    return (-s, "1") if a[1] == b[1] else (s * T[a[1] + b[1]][0], T[a[1] + b[1]][1])
qi = {a: b for a in Q for b in Q if qm(a, b) == (1, "1")}
def qg(gs):
    S = {(1, "1")}
    while True:
        N = S | {qm(a, b) for a in S for b in gs}
        if N == S: return S
        S = N
D6 = dih(6); maps = [(0, 1, 2), (1, 1, 1), (2, 2, 2)]; half = p4("(1 3)(2 4)")
facts = {
    "A3 is normal in S3 and not central": normal(S3, A3) and any(mul(g, h) != mul(h, g) for g in S3 for h in A3),
    "{e,(12)} is not normal in S3, and has index 3": not normal(S3, T3) and len(S3) // len(T3) == 3,
    "normal in normal is not normal, in D4": V <= D4 and normal(V, K) and normal(D4, V) and not normal(D4, K),
    "gK=Kg for the half turn, outside K": half not in K and {mul(half, k) for k in K} == {mul(k, half) for k in K},
    "every subgroup of the quaternion group is normal, and it is not abelian": all(qm(qm(g, h), qi[g]) in S for a in Q for b in Q for S in [qg([a, b])] for g in Q for h in S) and qm((1, "i"), (1, "j")) != qm((1, "j"), (1, "i")),
    "A4 has no subgroup of order 6": 6 not in map(len, subgroups(A4)),
    "groups of order 12 have 0, 1 or 3 such subgroups": sum(len(H) == 6 for H in subgroups(gen([tuple((i + 1) % 12 for i in range(12))]))) == 1 and sum(len(H) == 6 for H in subgroups(D6)) == 3,
    "e and the transpositions are four elements closed under conjugation": len({p for p in S3 if p == e3 or not even(p)}) == 4,
    "stabilisers in S3 of 1 and of 2": {p for p in S3 if p[0] == 0} == {e3, p3("(2 3)")} and {p for p in S3 if p[1] == 1} == {e3, p3("(1 3)")},
    "three maps: orbit 2, stabiliser 2": len({m[1] for m in maps}) == 2 and sum(m[1] == 1 for m in maps) == 2 and all(tuple(a[x] for x in b) in maps for a in maps for b in maps),
    "the subset of S3 with uneven piles": sorted([p[0] for p in S3 if p == e3 or not even(p)]) == [0, 0, 1, 2],
    "of A3 only e is central in S3": [h for h in A3 if all(mul(g, h) == mul(h, g) for g in S3)] == [e3],
    "survivors in S3 with three cosets": len({frozenset(mul(g, h) for h in T3) for g in S3}) == 3 and all({mul(g, h) for h in T3} == T3 == {mul(h, g) for h in T3} for g in T3) and all({mul(g, h) for h in T3} != S3 - T3 for g in S3),
}
for f, qs in seen.items(): print(f"{f:9} {len(qs):4} different exercises")
print(f"{len(facts)} examples")
bad += [k for k, v in facts.items() if not v]
print("All agree." if not bad else f"DISAGREE: {bad[:5]}")
raise SystemExit(bool(bad))
