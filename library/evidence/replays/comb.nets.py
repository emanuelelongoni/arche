"""Replay for the atoms comb.nets.*: puzzle groups of small graphs, by moving the hole."""
import itertools, sys
from math import factorial

def group(gens, n):
    one = tuple(range(n)); seen = {one}; todo = [one]
    while todo:
        x = todo.pop()
        for g in gens:
            y = tuple(g[i] for i in x)
            if y not in seen:
                seen.add(y); todo.append(y)
    return seen

def puzzle_order(adj, v):
    """Order of W_v from the number of positions reached with the hole at v (all positions are walked through)."""
    n = len(adj); start = tuple(-1 if i == v else i for i in range(n)); seen = {start}; todo = [start]; home = 0
    while todo:
        s = todo.pop(); h = s.index(-1); home += h == v
        for w in adj[h]:
            t = list(s); t[h], t[w] = t[w], -1; t = tuple(t)
            if t not in seen:
                seen.add(t); todo.append(t)
    return home, len(seen)

def connected(adj, out=()):
    V = [v for v in range(len(adj)) if v not in out]; seen = {V[0]}; todo = [V[0]]
    while todo:
        for w in adj[todo.pop()]:
            if w not in out and w not in seen: seen.add(w); todo.append(w)
    return len(seen) == len(V)

def bipartite(adj):
    c = {0: 0}; todo = [0]
    while todo:
        v = todo.pop()
        for w in adj[v]:
            if w not in c: c[w] = 1 - c[v]; todo.append(w)
            elif c[w] == c[v]: return False
    return True

def theta(a, b, c):
    V = ["x", "y"] + [f"a{i}" for i in range(1, a + 1)] + [f"b{i}" for i in range(1, b + 1)] + [f"c{i}" for i in range(1, c + 1)]
    ix = {v: i for i, v in enumerate(V)}; adj = [set() for _ in V]
    for k, m in (("a", a), ("b", b), ("c", c)):
        way = ["x"] + [f"{k}{i}" for i in range(1, m + 1)] + ["y"]
        for s, t in zip(way, way[1:]): adj[ix[s]].add(ix[t]); adj[ix[t]].add(ix[s])
    return V, ix, adj

def round_trip(V, ix, adj, out, back):
    """Permutation of the places when the hole goes x -> y along `out` and returns along `back`."""
    way = [0] + [i for i, v in enumerate(V) if v[0] == out] + [1] + [i for i, v in enumerate(V) if v[0] == back][::-1] + [0]
    tile = list(range(len(V))); h = 0
    for w in way[1:]:
        assert w in adj[h]; tile[h], tile[w] = tile[w], tile[h]; h = w
    p = [0] * len(V)
    for place, t in enumerate(tile): p[t] = place
    return tuple(p)

def cycles(p):
    seen = set(); out = []
    for i in range(len(p)):
        if i not in seen and p[i] != i:
            c = []
            while i not in seen: seen.add(i); c.append(i); i = p[i]
            out.append(c)
    return out

bad = 0
def check(what, ok):
    global bad
    if not ok: bad += 1; print("FAILED", what)

# 1. Every labelled 2-connected graph with 4 or 5 vertices that is not a cycle, and a sample of those with 6, against Wilson's theorem.
for n in (4, 5, 6):
    E = list(itertools.combinations(range(n), 2)); seen = 0; done = {}
    for mask in range(1 << len(E)):
        if bin(mask).count("1") <= n: continue          # a 2-connected graph that is no cycle has more than n edges
        adj = [set() for _ in range(n)]
        for i, (s, t) in enumerate(E):
            if mask >> i & 1: adj[s].add(t); adj[t].add(s)
        if min(map(len, adj)) < 2: continue
        key = (n, tuple(sorted((len(adj[v]), tuple(sorted(len(adj[w]) for w in adj[v])), sum(len(adj[v] & adj[w]) for w in adj[v])) for v in range(n))))
        if key in done and n == 6: continue             # one graph for each list of local data is enough for the sample
        if not connected(adj) or any(not connected(adj, (v,)) for v in range(n)): continue
        done[key] = 1; seen += 1
        home, _ = puzzle_order(adj, 0)
        check(("wilson", n, mask), home == factorial(n - 1) // (2 if bipartite(adj) else 1))
    print("2-connected graphs, not cycles, with", n, "vertices tried:", seen)

# 2. Graphs with seven vertices: all thetas, and theta(1,2,2) with one ear without or with one new vertex.
for a, b, c in [(0, 1, 4), (0, 2, 3), (1, 1, 3), (1, 2, 2)]:
    V, ix, adj = theta(a, b, c); home, total = puzzle_order(adj, 0)
    want = 120 if (a, b, c) == (1, 2, 2) else 720 // (2 if bipartite(adj) else 1)
    check(("theta", a, b, c), home == want); print("theta", (a, b, c), "order", home, "positions in one class", total)

# 3. The commutator, the turned commutators and the special words.
def mul(*ps):  # read from the right
    r = tuple(range(len(ps[0])))
    for p in reversed(ps): r = tuple(p[i] for i in r)
    return r
def inv(p): return tuple(sorted(range(len(p)), key=lambda i: p[i]))
def power(p, k): return mul(*([p] * k)) if k else tuple(range(len(p)))
def cyc(ix, n, *cs):
    p = list(range(n))
    for c in cs:
        c = c.split()
        for s, t in zip(c, c[1:] + c[:1]): p[ix[s]] = ix[t]
    return tuple(p)
tried = 0
for a in range(0, 7):
    for b in range(1, 8):
        for c in range(1, 9):       # the order of a, b, c is not assumed
            V, ix, adj = theta(a, b, c); n = len(V)
            p, q, r = round_trip(V, ix, adj, "a", "b"), round_trip(V, ix, adj, "c", "b"), round_trip(V, ix, adj, "a", "c")
            B = [f"b{i}" for i in range(1, b + 1)]; A = [f"a{i}" for i in range(a, 0, -1)]; C = [f"c{i}" for i in range(c, 0, -1)]
            check("p", p == cyc(ix, n, " ".join(B + ["y"] + A))); check("q", q == cyc(ix, n, " ".join(B + ["y"] + C)))
            check("r", r == cyc(ix, n, " ".join(C[::-1] + ["y"] + A)))
            d = mul(q, p, inv(q), inv(p)); b2 = "b2" if b > 1 else "y"
            check("d", d == (cyc(ix, n, f"b1 c{c} {b2}") if a == 0 else cyc(ix, n, f"a{a} c{c}", f"b1 {b2}")))
            if a:
                for j in range(2, b + c):
                    if j in (b, b + 1, c, c + 1): continue
                    s = power(mul(d, power(q, j), d, power(inv(q), j)), 2)
                    check(("turn", a, b, c, j), [len(x) for x in cycles(s)] == [3]); tried += 1
print("turned commutators tried:", tried)
for t, w, k in [((1, 2, 3), "RP", 4), ((2, 2, 2), "qqp", 2), ((2, 2, 3), "qqp", 5), ((2, 2, 4), "rQRqp", 2)]:
    V, ix, adj = theta(*t); g = {"p": round_trip(V, ix, adj, "a", "b"), "q": round_trip(V, ix, adj, "c", "b"), "r": round_trip(V, ix, adj, "a", "c")}
    g |= {x.upper(): inv(y) for x, y in g.items()}
    x = mul(*(g[y] for y in w)); check(("word", t), [len(z) for z in cycles(power(x, k))] == [3])
    print(t, w, ["(" + " ".join(V[i] for i in z) + ")" for z in cycles(x)])
def covered(s, t): return any(j not in (s, s + 1, t, t + 1) for j in range(2, s + t))
left = [(a, b, c) for a in range(1, 13) for b in range(a, 13) for c in range(b, 13) if not a == b == 1 and not (covered(a, b) or covered(a, c) or covered(b, c))]
check("cases left", left == [(1, 2, 2), (1, 2, 3), (2, 2, 2), (2, 2, 3), (2, 2, 4)]); print("cases without a turned commutator:", left)

# 4. The exceptional graph and the projective line over the field with five elements.
V, ix, adj = theta(1, 2, 2); num = {"a1": 5, "b1": 0, "b2": 1, "y": 2, "c2": 3, "c1": 4}
def mob(al, be, ga, de):
    def f(z):
        s, t = ((al * z + be) % 5, (ga * z + de) % 5) if z < 5 else (al, ga)
        return 5 if t == 0 else s * pow(t, 3, 5) % 5
    return tuple(f(z) for z in range(6))
P = {mob(*m) for m in itertools.product(range(5), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 5}
W = group([tuple(num[V[round_trip(V, ix, adj, o, k)[ix[{v: u for u, v in num.items()}[z]]]]] for z in range(6)) for o, k in (("a", "b"), ("c", "b"))], 6)
check("projective line", W == P and len(P) == 120); print("the group of theta(1,2,2) is the group of fractional linear maps:", W == P, len(P))

# 5. theta(1,2,2) with one more ear, and the two triangles, and rings with one more line.
base = theta(1, 2, 2)[2]
for e in (0, 1):
    for s, t in itertools.combinations(range(7), 2):
        if e == 0 and t in base[s]: continue
        adj2 = [set(x) for x in base] + [set() for _ in range(e)]; way = [s] + list(range(7, 7 + e)) + [t]
        for i, j in zip(way, way[1:]): adj2[i].add(j); adj2[j].add(i)
        home, _ = puzzle_order(adj2, 0); check(("ear", e, s, t), home == factorial(6 + e) // (2 if bipartite(adj2) else 1))
print("theta(1,2,2) with one ear with at most one new vertex: done")
home, total = puzzle_order([{1, 2, 3, 4}, {0, 2}, {0, 1}, {0, 4}, {0, 3}], 0); check("triangles", home == 4 and total == 20); print("two triangles:", home, "orders,", 120 // total, "classes")
for n in range(3, 7):
    ring = [{(i - 1) % (n + 1), (i + 1) % (n + 1)} for i in range(n + 1)]; check(("ring", n), puzzle_order(ring, 0)[0] == n)
    for k in range(3, n + 1):
        g = [set(x) for x in ring]; g[0].add(k - 1); g[k - 1].add(0); l = n + 3 - k
        if l < 3: continue
        check(("line", n, k), puzzle_order(g, 0)[0] == (factorial(n) if k % 2 or l % 2 else factorial(n) // 2))
print("rings with one more line: done"); print("failures:", bad); sys.exit(bool(bad))
