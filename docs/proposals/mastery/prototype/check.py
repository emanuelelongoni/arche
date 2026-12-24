"""Work the exercises out a second time, from the definitions, with none of the page's own code.

    python3 check.py        needs node, which only prints the exercises as the page makes them
"""
import itertools as it
import json
import math
import pathlib
import subprocess

HERE = pathlib.Path(__file__).parent
N = 300
JS = """
globalThis.G=require('./groups.js');const F=require('./families.js');
const out=[];for(const k in F)for(let i=0;i<%d;i++){const c=F[k]();out.push({k,key:c.key,rows:c.rows&&c.rows.map(r=>r.key),options:c.options,data:c.data});}
process.stdout.write(JSON.stringify(out));
""" % N
cards = json.loads(subprocess.check_output(["node", "-e", JS], cwd=HERE))

# Permutations as tuples of images of 0, 1, …; mul(a, b) does b first.
mul = lambda a, b: tuple(a[b[i]] for i in range(len(b)))
inv = lambda a: tuple(sorted(range(len(a)), key=lambda i: a[i]))
sign = lambda a: (-1) ** sum(a[i] > a[j] for i, j in it.combinations(range(len(a)), 2))


def cyc(text, n):
    p = list(range(n))
    for c in text.strip("()").split(")("):
        v = [int(x) - 1 for x in c.split()]
        for x, y in zip(v, v[1:] + v[:1]):
            p[x] = y
    return tuple(p)


S = lambda n: set(it.permutations(range(n)))
GROUPS = {"S3": S(3), "S4": S(4), "A4": {p for p in S(4) if sign(p) == 1},
          "D4": {p for p in S(4) if all((p[i] - p[(i + 1) % 4]) % 4 in (1, 3) for i in range(4))}}


def tex(p):
    out, seen = "", set()
    for i in range(len(p)):
        c, j = [], i
        while j not in seen:
            seen.add(j); c.append(str(j + 1)); j = p[j]
        if len(c) > 1:
            out += "(" + "\\,".join(c) + ")"
    return out or "e"


def subgroup(H, G):
    return H <= G and all(mul(a, inv(b)) in H for a in H for b in H)


T = lambda xs: {tuple(x) for x in xs}
count = {}
for c in cards:
    k, d = c["k"], c["data"]
    key = set(c["key"]) if isinstance(c.get("key"), list) else c.get("key")
    if "H" in d:
        G, H = GROUPS[d["name"]], T(d["H"])
        assert subgroup(H, G) and 1 < len(H) < len(G)
    if k == "members":
        g = tuple(d["g"])
        C = {mul(g, h) if d["side"] == "left" else mul(h, g) for h in H}
        assert {c["options"][i].strip("$") for i in key} == {tex(x) for x in C} and len(c["options"]) == len(G)
    elif k == "count":
        H = {x for x in range(d["n"]) if x % d["d"] == 0}
        cs = {frozenset((x + h) % d["n"] for h in H) for x in range(d["n"])}
        assert c["rows"] == [len(cs), len(H)]
    elif k == "same":
        a, b = tuple(d["a"]), tuple(d["b"])
        assert ({mul(a, h) for h in H} == {mul(b, h) for h in H}) == (key == 0)
    elif k == "apart":
        g = tuple(d["g"])
        sets = [{mul(g, h) for h in H}, {mul(h, g) for h in H}, {mul(mul(g, h), inv(g)) for h in H}]
        shown = [set(o.strip("$").replace("\\lbrace ", "").replace(" \\rbrace", "").split(", ")) for o in c["options"]]
        want = {tex(x) for x in sets[d["want"]]}
        assert [s == want for s in shown] == [i == key for i in range(3)]
    elif k == "relation":
        n, R = d["n"], {(a, b) for a in range(6) for b in range(6) if (b - a) % 6 in d["S"]}
        holds = [all((a, a) in R for a in range(n)), all((b, a) in R for a, b in R), all((a, z) in R for a, b in R for y, z in R if b == y)]
        assert key == ({i for i in range(3) if holds[i]} or {3}), d
    elif k == "missed":
        f = [i // d["m"] for i in range(d["m"] * d["im"])]
        assert c["rows"] == [d["im"] + d["miss"] - len(set(f))]
    elif k == "uniform":
        n = d["n"]
        if "prime to" in d["text"]:
            dom, f = [x for x in range(1, n) if math.gcd(x, n) == 1], lambda x: x * x % n
        elif "x^2" in d["text"]:
            dom, f = range(n), lambda x: x * x % n
        else:
            dom, f = range(n), lambda x: d["k"] * x % n
        vals = [f(x) for x in dom]
        assert (len({vals.count(v) for v in vals}) == 1) == (key == 0)
    elif k == "squeeze":
        ok = {m for m in range(1, d["n"] + 1) if d["n"] % m == 0 and m % d["a"] == 0 and m % d["b"] == 0}
        assert {int(c["options"][i].strip("$")) for i in key} == ok
    elif k == "tower":
        a, b = d["a"], d["b"]
        assert c["rows"] == [len({x % (a * b) for x in range(-300, 300) if x % a == 0}), len({x % (a * b) for x in range(-300, 300) if x % a == 1 % a})]
    elif k == "place":
        t, h = c["rows"]
        assert t in d["T"] and h % d["m"] == 0 and t + h == d["g"] and len({x % d["m"] for x in d["T"]}) == len(d["T"]) == d["m"]
    else:
        raise SystemExit("no check for " + k)
    count[k] = count.get(k, 0) + 1
print(len(cards), "generated exercises agree:", ", ".join(count))

# What the fixed texts say about finite groups.
S3, S4, A4, e3 = GROUPS["S3"], GROUPS["S4"], GROUPS["A4"], (0, 1, 2)
p = lambda t, n=3: cyc(t, n)
H, a, b = {e3, p("(1 2)")}, p("(1 3)"), p("(1 2 3)")
L = lambda g, X: frozenset(mul(g, x) for x in X)
Rt = lambda X, g: frozenset(mul(x, g) for x in X)
Cj = lambda g, X: frozenset(mul(mul(g, x), inv(g)) for x in X)
say = {
    "(1 2)K": L(p("(1 2)"), {e3, a}) == {p("(1 2)"), p("(1 3 2)")},
    "gH, Hg, gHg^-1 on the coset page": (L(a, H), Rt(H, a), Cj(a, H)) == ({a, b}, {a, p("(1 3 2)")}, {e3, p("(2 3)")}),
    "class of (1 2) has three elements": len({mul(mul(g, p("(1 2)")), inv(g)) for g in S3}) == 3,
    "left equal, right not": L(a, H) == L(b, H) and Rt(H, a) != Rt(H, b),
    "a^-1 b and ab^-1": (mul(inv(a), b), mul(a, inv(b))) == (p("(1 2)"), p("(2 3)")),
    "only x -> ba^-1 x carries aH to bH": [all({f(x, g, h) for x in L(g, K)} == L(h, K) for K in (H, {e3, a}) for g in S3 for h in S3) for f in (
        lambda x, g, h: mul(mul(x, inv(g)), h), lambda x, g, h: mul(mul(h, inv(g)), x), lambda x, g, h: mul(mul(inv(g), h), x), lambda x, g, h: mul(mul(h, x), inv(g)))] == [False, True, False, False],
    "only x -> xa^-1 b carries Ha to Hb": [all({f(x, g, h) for x in Rt(H, g)} == Rt(H, h) for g in S3 for h in S3) for f in (
        lambda x, g, h: mul(mul(h, inv(g)), x), lambda x, g, h: mul(mul(x, inv(g)), h), lambda x, g, h: mul(mul(x, h), inv(g)))] == [False, True, False],
    "S4: aH = bH when 4 goes to the same place": all((L(g, K) == L(h, K)) == (g[3] == h[3]) and (Rt(K, g) == Rt(K, h)) == (inv(g)[3] == inv(h)[3]) for K in [{x for x in S4 if x[3] == 3}] for g in S4 for h in S4),
    "well defined on gH": [all(f(g) == f(mul(g, h)) for g in S3 for h in H) for f in (lambda g: Rt(H, inv(g)), lambda g: Rt(H, g), lambda g: Cj(g, H), lambda g: L(mul(g, g), H))] == [True, False, True, False],
    "sizes of HgH in S3": sorted({len({mul(mul(x, g), y) for x in H for y in H}) for g in S3}) == [2, 4],
    "|HK| = 4": len({mul(x, y) for x in H for y in {e3, a}}) == 4,
    "A4 has no subgroup of order 6, and squares fill it": not any(subgroup(set(c) | {(0, 1, 2, 3)}, A4) for c in it.combinations(sorted(A4 - {(0, 1, 2, 3)}), 5)) and sum(1 for g in A4 if g != (0, 1, 2, 3) and any(mul(x, x) == g for x in A4)) == 8,
    "index 3, no power below 6": min(n for n in range(1, 13) if all(__import__("functools").reduce(mul, [g] * n) in H for g in S3)) == 6,
    "S4: g^12 = e": all(__import__("functools").reduce(mul, [g] * 12) == (0, 1, 2, 3) for g in S4),
}

D6r = tuple((i + 1) % 6 for i in range(6)); D6s = tuple(-i % 6 for i in range(6)); D6 = {tuple(range(6))}
while True:
    new = D6 | {mul(x, y) for x in D6 for y in (D6r, D6s)}
    if new == D6: break
    D6 = new
say["hexagon: three subgroups of order 6"] = len(D6) == 12 and sum(subgroup(set(c) | {tuple(range(6))}, D6) for c in it.combinations(sorted(D6 - {tuple(range(6))}), 5)) == 3
say["LEVEL has 30 words"] = len(set(it.permutations("LEVEL"))) == 30
say["six people in pairs: 15"] = len({frozenset(frozenset(q[i:i + 2]) for i in (0, 2, 4)) for q in it.permutations(range(6))}) == 15
say["round table: 6"] = len({min(q[i:] + q[:i] for i in range(4)) for q in it.permutations(range(4))}) == 6
strings = ["".join(s) for s in it.product("bw", repeat=4)]
neck = [min(s[i:] + s[:i] for i in range(4)) for s in strings]
say["necklaces: 1 1 2 4 4 4"] = sorted(neck.count(x) for x in set(neck)) == [1, 1, 2, 4, 4, 4]
say["fixed strings 16 2 4 2"] = [sum(s == s[i:] + s[:i] for s in strings) for i in range(4)] == [16, 2, 4, 2]
tr = lambda A, n: {frozenset((x + t) % n for x in A) for t in range(n)}
say["{0,…,4} in Z/20 has 20 translates"] = len(tr(range(5), 20)) == 20
part = lambda sets: all(not A & B for A, B in it.combinations(sets, 2))
subs = lambda A, n: all((x - y) % n in A for x in A for y in A)
say["translates never overlap exactly for cosets of subgroups"] = all(part(tr(A, n)) == subs({(x - A[0]) % n for x in A}, n) for n in (4, 6, 8, 12) for r in range(1, n + 1) for A in it.combinations(range(n), r))
print("fails:", [k for k, v in say.items() if not v] or "none", "of", len(say), "statements")

# The tilings of Z/12 by sets of three, for the assignment.
Z = frozenset(range(12))
tiles, periodic = [], True
per = lambda A: any(frozenset((x + t) % 12 for x in A) == frozenset(A) for t in range(1, 12))
for A in it.combinations(range(1, 12), 2):
    A = (0,) + A
    Ts = [T4 for T4 in it.combinations(range(12), 4) if len({(x + t) % 12 for x in A for t in T4}) == 12]
    if Ts:
        tiles.append(A)
        periodic &= all(per(A) or per(t) for t in Ts)
print(len(tiles), "sets {0, x, y} tile Z/12; in every tiling one side is periodic:", periodic, "; {0,1,2}:", (0, 1, 2) in tiles, "; {0,1,3}:", (0, 1, 3) in tiles)
print(tiles)
