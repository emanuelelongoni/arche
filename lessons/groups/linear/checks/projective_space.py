"""Checks of the concrete claims in 07-projective-space.md.

Run from the cluster directory: python3 checks/projective_space.py
Plain Python, with sympy only for one membership test in a permutation group.
Fields are built with exact arithmetic as in the cluster's conventions: F_p as integers
mod p and F_4 = F_2[w]/(w^2 + w + 1), an element being stored as the integer whose base-p
digits (lowest first) are its coefficients, so in F_4 the element w is 2 and w^2 = w + 1
is 3. A vector is a tuple; a matrix is a tuple of rows and acts on column vectors on the
left. A point of P^(n-1)(F) is stored as its spanning vector whose first non-zero
coordinate is 1. A line is the frozenset of its points; a hyperplane is stored through
the normalised row form whose kernel it is.
"""
from itertools import product, permutations, combinations
from math import gcd, factorial
class Field:
    def __init__(self, p, k=1, modulus=None):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        dig = lambda a: [(a // p ** i) % p for i in range(k)]
        num = lambda ds: sum(d * p ** i for i, d in enumerate(ds))
        def pmul(a, b):
            c = [0] * (2 * k - 1)
            for i, x in enumerate(dig(a)):
                for j, y in enumerate(dig(b)):
                    c[i + j] += x * y
            for d in range(2 * k - 2, k - 1, -1):
                t, c[d] = c[d], 0
                for i, m in enumerate(modulus or [0]):
                    c[d - k + i] -= t * m
            return num([x % p for x in c[:k]])
        self.add = [[num([(x + y) % p for x, y in zip(dig(a), dig(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        for a, b, c in product(range(q), repeat=3):
            assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
            assert self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c]

F = {2: Field(2), 3: Field(3), 5: Field(5), 7: Field(7), 4: Field(2, 2, [1, 1])}

def vadd(f, u, v): return tuple(f.add[a][b] for a, b in zip(u, v))
def smul(f, c, v): return tuple(f.mul[c][a] for a in v)
def dot(f, u, v):
    s = 0
    for a, b in zip(u, v): s = f.add[s][f.mul[a][b]]
    return s
def mv(f, m, v): return tuple(dot(f, r, v) for r in m)
def mm(f, a, b):
    cols = list(zip(*b))
    return tuple(tuple(dot(f, r, c) for c in cols) for r in a)
def tr(m): return tuple(zip(*m))
def ident(n): return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
def det(f, m):
    m = [list(r) for r in m]; n = len(m); d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c]), None)
        if piv is None: return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]; d = f.neg[d]
        d = f.mul[d][m[c][c]]; iv = f.inv[m[c][c]]
        for r in range(c + 1, n):
            t = f.mul[m[r][c]][iv]
            if t:
                m[r] = [f.add[x][f.neg[f.mul[t][y]]] for x, y in zip(m[r], m[c])]
    return d
def rank(f, m):
    m = [list(r) for r in m]; rk = 0; ncol = len(m[0])
    for c in range(ncol):
        piv = next((r for r in range(rk, len(m)) if m[r][c]), None)
        if piv is None: continue
        m[rk], m[piv] = m[piv], m[rk]; iv = f.inv[m[rk][c]]
        for r in range(len(m)):
            if r != rk and m[r][c]:
                t = f.mul[m[r][c]][iv]
                m[r] = [f.add[x][f.neg[f.mul[t][y]]] for x, y in zip(m[r], m[rk])]
        rk += 1
    return rk
def minv(f, m):
    n = len(m); a = [list(r) + list(e) for r, e in zip(m, ident(n))]
    for c in range(n):
        piv = next(r for r in range(c, n) if a[r][c])
        a[c], a[piv] = a[piv], a[c]; iv = f.inv[a[c][c]]
        a[c] = [f.mul[iv][x] for x in a[c]]
        for r in range(n):
            if r != c and a[r][c]:
                t = a[r][c]
                a[r] = [f.add[x][f.neg[f.mul[t][y]]] for x, y in zip(a[r], a[c])]
    return tuple(tuple(r[n:]) for r in a)
def norm(f, v):
    c = next(x for x in v if x)
    return smul(f, f.inv[c], v)
def points(f, n):
    return sorted({norm(f, v) for v in product(range(f.q), repeat=n) if any(v)})
def GL(f, n):
    out = []
    for e in product(range(f.q), repeat=n * n):
        m = tuple(tuple(e[i * n:(i + 1) * n]) for i in range(n))
        if det(f, m): out.append(m)
    return out
def E(f, n, i, j, c):
    return tuple(tuple(c if (r, s) == (i, j) else int(r == s) for s in range(n)) for r in range(n))
def sl_gens(f, n):
    return [E(f, n, i, j, c) for i in range(n) for j in range(n) if i != j for c in range(1, f.q)]
def gl_gens(f, n):
    return sl_gens(f, n) + [tuple(tuple((d if r == n - 1 else 1) if r == s else 0 for s in range(n)) for r in range(n)) for d in range(2, f.q)]
def act(f, m, x): return norm(f, mv(f, m, x))
def orbit(start, gens, action):
    seen = {start}; todo = [start]
    while todo:
        x = todo.pop()
        for g in gens:
            y = action(g, x)
            if y not in seen: seen.add(y); todo.append(y)
    return seen
def orbits(X, gens, action):
    X = set(X); out = []
    while X:
        o = orbit(next(iter(X)), gens, action); out.append(o); X -= o
    return out
def gl_order(q, n):
    r = 1
    for i in range(n): r *= q ** n - q ** i
    return r
def span_pts(f, vs):
    out = set()
    for cs in product(range(f.q), repeat=len(vs)):
        v = tuple([0] * len(vs[0]))
        for c, w in zip(cs, vs): v = vadd(f, v, smul(f, c, w))
        if any(v): out.add(norm(f, v))
    return frozenset(out)
def lines(f, n):
    P = points(f, n)
    return sorted({span_pts(f, [a, b]) for a, b in combinations(P, 2)}, key=sorted)
def hyperplanes(f, n):
    P = points(f, n)
    return {h: frozenset(x for x in P if dot(f, h, x) == 0) for h in P}   # h is the row form, normalised
def perm_of(f, m, P, idx): return tuple(idx[act(f, m, x)] for x in P)
def pmul(a, b): return tuple(a[i] for i in b)
def pinv(a):
    r = [0] * len(a)
    for i, x in enumerate(a): r[x] = i
    return tuple(r)
def cyc(a):
    seen = set(); out = []
    for i in range(len(a)):
        if i not in seen:
            l = 0; j = i
            while j not in seen: seen.add(j); j = a[j]; l += 1
            out.append(l)
    return tuple(sorted(out, reverse=True))
def closure(gens, n):
    idp = tuple(range(n)); S = {idp}; todo = [idp]
    while todo:
        x = todo.pop()
        for g in gens:
            y = pmul(g, x)
            if y not in S: S.add(y); todo.append(y)
    return S


from math import lcm
from fractions import Fraction


def done(unit, note=""):
    print("ok", unit, note)


def npoints(q, n):
    return (q ** n - 1) // (q - 1)


def gauss(q, n, k):
    num = den = 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def order(p):
    return lcm(*cyc(p))


def fixed(p):
    return sum(1 for i, x in enumerate(p) if i == x)


def sign(p):
    return (-1) ** sum(l - 1 for l in cyc(p))


def collinear(f, x, y, z):
    return rank(f, [x, y, z]) <= 2


def transpose_inverse(f, m):
    return tr(minv(f, m))


name = lambda x: "".join(map(str, x))

# ---------------------------------------------------------------------------------------
# The Fano plane and GL_3(F_2); the line over F_2 and GL_2(F_2)
# ---------------------------------------------------------------------------------------
f2 = F[2]
G3 = GL(f2, 3)
P7 = points(f2, 3)
I7 = {x: i for i, x in enumerate(P7)}
L7 = lines(f2, 3)
perm3 = {m: perm_of(f2, m, P7, I7) for m in G3}
PERMS3 = set(perm3.values())
H7 = hyperplanes(f2, 3)
line_index = {l: i for i, l in enumerate(L7)}


def line_perm(m):
    return tuple(line_index[frozenset(act(f2, m, x) for x in l)] for l in L7)


lperm3 = {m: line_perm(m) for m in G3}

# pair
G2 = GL(f2, 2)
P3 = points(f2, 2)
assert len(G2) == 6 and len(P3) == 3
assert len({perm_of(f2, m, P3, {x: i for i, x in enumerate(P3)}) for m in G2}) == 6
assert len(G3) == 168 == 7 * 6 * 4 and len(PERMS3) == 168
assert len(P7) == 7 and len(L7) == 7 and all(len(l) == 3 for l in L7)
assert all(sum(x in l for l in L7) == 3 for x in P7)
assert all(sum(x in l and y in l for l in L7) == 1 for x, y in combinations(P7, 2))
assert all(len(a & b) == 1 for a, b in combinations(L7, 2))
assert all(frozenset([x, y, vadd(f2, x, y)]) in L7 for x, y in combinations(P7, 2))
triples = [t for t in permutations(P7, 3)]
col = [t for t in triples if collinear(f2, *t)]
non = [t for t in triples if not collinear(f2, *t)]
assert len(triples) == 210 and len(col) == 42 and len(non) == 168
act3 = lambda m, t: tuple(act(f2, m, x) for x in t)
orbs = orbits(triples, G3, act3)
assert sorted(map(len, orbs)) == [42, 168]
t0 = ((1, 0, 0), (0, 1, 0), (1, 1, 0))
assert sum(act3(m, t0) == t0 for m in G3) == 4
assert sum(act3(m, ((1, 0, 0), (0, 1, 0), (0, 0, 1))) == ((1, 0, 0), (0, 1, 0), (0, 0, 1)) for m in G3) == 1
pairs2 = list(permutations(P3, 2))
assert len(pairs2) == 6 and len(orbits(pairs2, G2, lambda m, t: tuple(act(f2, m, x) for x in t))) == 1
done("grp.linear.pair-three-points-and-seven-points")

# ---------------------------------------------------------------------------------------
# Definition: counts, kernel, eigenlines
# ---------------------------------------------------------------------------------------
for q, n in [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2), (5, 3), (7, 2)]:
    assert len(points(F[q], n)) == npoints(q, n)
for q, n in [(2, 3), (3, 3), (2, 4), (4, 3)]:
    f = F[q]
    Ls = lines(f, n)
    Ps = points(f, n)
    assert len(Ls) == gauss(q, n, 2) and all(len(l) == q + 1 for l in Ls)
    assert all(sum(x in l and y in l for l in Ls) == 1 for x, y in list(combinations(Ps, 2))[:60])
    Hs = hyperplanes(f, n)
    assert len(set(Hs.values())) == npoints(q, n) and all(len(h) == npoints(q, n - 1) for h in Hs.values())
GL33 = GL(F[3], 3)
assert len(GL33) == gl_order(3, 3) == 11232
P13 = points(F[3], 3)
for q, n, grp in [(2, 3, G3), (3, 3, GL33), (2, 2, G2)]:
    f = F[q]
    Ps = points(f, n)
    kern = [m for m in grp if all(act(f, m, x) == x for x in Ps)]
    assert len(kern) == q - 1 and all(m[i][j] == 0 for m in kern for i in range(n) for j in range(n) if i != j)


def eigen_count(f, m):
    """Number of fixed points predicted from eigenspace dimensions."""
    n = len(m)
    tot = 0
    for lam in range(1, f.q):
        mm_ = tuple(tuple(f.add[m[i][j]][f.neg[lam] if i == j else 0] for j in range(n)) for i in range(n))
        d = n - rank(f, mm_)
        tot += (f.q ** d - 1) // (f.q - 1)
    return tot


for q, n, grp in [(2, 3, G3), (3, 3, GL33)]:
    f = F[q]
    Ps = points(f, n)
    for m in grp:
        assert sum(act(f, m, x) == x for x in Ps) == eigen_count(f, m)
done("grp.linear.projective-space-action", "(instances only: counts for eleven (q, n); kernels and fixed points for GL_2(F_2), GL_3(F_2), GL_3(F_3))")

# ---------------------------------------------------------------------------------------
# 2-transitivity of SL_n, orbits on triples, frames
# ---------------------------------------------------------------------------------------
for q, n in [(2, 2), (3, 2), (4, 2), (5, 2), (7, 2), (2, 3), (3, 3), (4, 3), (5, 3), (2, 4), (3, 4)]:
    f = F[q]
    Ps = points(f, n)
    gens = sl_gens(f, n)
    assert all(det(f, g) == 1 for g in gens)
    a2 = lambda m, t: (act(f, m, t[0]), act(f, m, t[1]))
    o = orbit((Ps[0], Ps[1]), gens, a2)
    assert len(o) == len(Ps) * (len(Ps) - 1)
done("grp.linear.sl-two-transitive-on-points", "(instances only) (q, n) = (2,2) (3,2) (4,2) (5,2) (7,2) (2,3) (3,3) (4,3) (5,3) (2,4) (3,4)")

for q, n in [(2, 3), (3, 3), (4, 3), (2, 4)]:
    f = F[q]
    Ps = points(f, n)
    N = len(Ps)
    gens = sl_gens(f, n)
    a3 = lambda m, t: tuple(act(f, m, x) for x in t)
    e = ident(n)
    o_non = orbit((e[0], e[1], e[2]), gens, a3)
    o_col = orbit((e[0], e[1], norm(f, vadd(f, e[0], e[1]))), gens, a3)
    assert len(o_col) == N * (N - 1) * (q - 1) and len(o_non) == N * (N - 1) * (N - q - 1)
    assert len(o_col) + len(o_non) == N * (N - 1) * (N - 2)
    assert all(collinear(f, *t) for t in o_col) and not any(collinear(f, *t) for t in o_non)
# n = 2: GL_2 has one orbit on triples of distinct points
for q in [2, 3, 4, 5]:
    f = F[q]
    Ps = points(f, 2)
    if len(Ps) >= 3:
        o = orbit(tuple(Ps[:3]), gl_gens(f, 2), lambda m, t: tuple(act(f, m, x) for x in t))
        assert len(o) == (q + 1) * q * (q - 1)
done("grp.linear.collinear-triples", "(instances only) (q, n) = (2,3) (3,3) (4,3) (2,4)")


def is_frame(f, n, t):
    return all(rank(f, [t[i] for i in range(n + 1) if i != j]) == n for j in range(n + 1))


def std_frame(f, n):
    e = ident(n)
    return tuple(e) + (tuple([1] * n),)


_frames = {}


def count_frames(f, n):
    """Count frames by extending independent tuples of points."""
    if (f.q, n) in _frames:
        return _frames[(f.q, n)]
    Ps = points(f, n)
    count = 0

    def rec(chosen):
        nonlocal count
        if len(chosen) == n:
            count += sum(1 for x in Ps if is_frame(f, n, chosen + [x]))
            return
        for x in Ps:
            if rank(f, chosen + [x]) == len(chosen) + 1:
                rec(chosen + [x])
    rec([])
    _frames[(f.q, n)] = count
    return count


for q, n in [(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (2, 4)]:
    f = F[q]
    pgl = gl_order(q, n) // (q - 1)
    assert count_frames(f, n) == pgl
    o = orbit(std_frame(f, n), gl_gens(f, n), lambda m, t: tuple(act(f, m, x) for x in t))
    assert len(o) == pgl
    if pgl < 6000:
        assert all(is_frame(f, n, t) for t in o)
f = F[4]
P21 = points(f, 3)
assert 21 * 20 * 16 * 9 == 60480 == gl_order(4, 3) // 3  # successive choices in P^2(F_4)
# trivial stabiliser of the standard frame
for q, n, grp in [(2, 3, G3), (3, 3, GL33), (2, 2, G2), (3, 2, GL(F[3], 2)), (5, 2, GL(F[5], 2)), (4, 2, GL(F[4], 2))]:
    f = F[q]
    fr = std_frame(f, n)
    st = [m for m in grp if all(act(f, m, x) == x for x in fr)]
    assert len(st) == q - 1 and all(m[i][j] == 0 for m in st for i in range(n) for j in range(n) if i != j)
    diag_only = [m for m in grp if all(act(f, m, x) == x for x in fr[:n])]
    assert len(diag_only) == (q - 1) ** n
done("grp.linear.projective-frames", "(instances only) (q, n) = (2,2) (3,2) (4,2) (5,2) (2,3) (3,3) (2,4)")
assert 3 == npoints(2, 2) and 3 * 2 * 1 == 6
done("grp.linear.projective-frames.proof-count-the-frames-over-a-finite-field", "(instances only: the cases above)")

# ---------------------------------------------------------------------------------------
# The stabiliser of a point
# ---------------------------------------------------------------------------------------
GL42 = GL(f2, 4)
assert len(GL42) == 20160
GL25 = GL(F[5], 2)
for q, n, grp in [(2, 3, G3), (3, 3, GL33), (2, 4, GL42), (5, 2, GL25), (2, 2, G2)]:
    f = F[q]
    e1 = ident(n)[0]
    Pst = [m for m in grp if act(f, m, e1) == e1]
    assert all(all(m[i][0] == 0 for i in range(1, n)) for m in Pst)
    assert len(Pst) == sum(1 for m in grp if all(m[i][0] == 0 for i in range(1, n)))
    assert len(Pst) == q ** (n - 1) * (q - 1) * (gl_order(q, n - 1) if n > 1 else 1)
    assert len(Pst) * npoints(q, n) == len(grp)
    Q = [m for m in Pst if m[0][0] == 1 and all(m[i][j] == int(i == j) for i in range(1, n) for j in range(1, n))]
    assert len(Q) == q ** (n - 1)
    Qs = set(Q)
    I = ident(n)
    # Q minus the identity = the transvections whose direction is <e_1>
    trans = []
    for m in grp:
        N = tuple(tuple(f.add[m[i][j]][f.neg[1] if i == j else 0] for j in range(n)) for i in range(n))
        if m != I and rank(f, N) == 1 and not any(any(r) for r in mm(f, N, N)):
            if all(N[i][j] == 0 for i in range(1, n) for j in range(n)):   # image of N is <e_1>
                trans.append(m)
    assert set(trans) == Qs - {I}
    # abelian, normal in the stabiliser, with the stated conjugation formula
    assert all(mm(f, a, b) == mm(f, b, a) for a in Q for b in Q)
    sample = Pst if len(Pst) <= 900 else Pst[::7]
    for g in sample:
        gi = minv(f, g)
        a = g[0][0]
        A = tuple(r[1:] for r in g[1:])
        Ai = minv(f, A) if n > 1 else ()
        for w in Q:
            c = mm(f, mm(f, g, w), gi)
            assert c in Qs
            wrow = (w[0][1:],)
            expect = smul(f, a, mm(f, wrow, Ai)[0])
            assert c[0][1:] == expect
    # the map to F^* x GL_{n-1} is onto with kernel Q
    images = {(m[0][0], tuple(r[1:] for r in m[1:])) for m in Pst}
    assert len(images) == (q - 1) * gl_order(q, n - 1) and len(Pst) == len(images) * len(Q)
    # the stabiliser is transitive on the remaining points; Q is not when n >= 3
    Ps = points(f, n)
    rest = [x for x in Ps if x != e1]
    assert len(orbits(rest, Pst, lambda m, x: act(f, m, x))) == 1
    qorb = orbits(rest, Q, lambda m, x: act(f, m, x))
    assert len(qorb) == npoints(q, n - 1) and all(len(o) == q for o in qorb)
    assert all(span_pts(f, [e1, next(iter(o))]) == frozenset(o | {e1}) for o in qorb)
done("grp.linear.point-stabiliser-structure", "(instances only) GL_3(F_2), GL_3(F_3), GL_4(F_2), GL_2(F_5), GL_2(F_2)")

# ---------------------------------------------------------------------------------------
# Points and hyperplanes
# ---------------------------------------------------------------------------------------
for q, n, grp in [(2, 3, G3), (3, 3, GL33), (2, 4, GL42), (5, 2, GL25)]:
    f = F[q]
    Hs = hyperplanes(f, n)
    Ps = points(f, n)
    inv_of = {v: k for k, v in Hs.items()}
    sample = grp if len(grp) <= 500 else grp[::4] if len(grp) <= 12000 else grp[::9]
    for m in sample:
        ti = transpose_inverse(f, m)
        nfix_h = 0
        for h, pts in Hs.items():
            img = frozenset(act(f, m, x) for x in pts)
            assert inv_of[img] == act(f, ti, h)          # delta(g.H) = g^{-T} . delta(H)
            nfix_h += img == pts
        assert nfix_h == sum(act(f, m, x) == x for x in Ps)
    e1 = ident(n)[0]
    Sst = [m for m in grp if act(f, m, e1) == e1 and det(f, m) == 1]
    fixed_h = [h for h, pts in Hs.items() if all(frozenset(act(f, m, x) for x in pts) == pts for m in Sst)]
    if n == 2:
        assert fixed_h == [(0, 1)] and Hs[(0, 1)] == frozenset([e1])
        assert all(len(pts) == 1 and dot(f, h, next(iter(pts))) == 0 for h, pts in Hs.items())
    else:
        assert fixed_h == []
done("grp.linear.points-and-hyperplanes", "(instances only) GL_3(F_2) and GL_2(F_5) in full, every fourth element of GL_3(F_3), every ninth of GL_4(F_2)")

# ---------------------------------------------------------------------------------------
# The Fano plane theorem
# ---------------------------------------------------------------------------------------
lines_idx = {frozenset(I7[x] for x in l) for l in L7}
coll = [s for s in permutations(range(7)) if all(frozenset(s[i] for i in l) in lines_idx for l in lines_idx)]
assert len(coll) == 168 and set(coll) == PERMS3
a, b, c = I7[(1, 0, 0)], I7[(0, 1, 0)], I7[(0, 0, 1)]
assert [s for s in coll if s[a] == a and s[b] == b and s[c] == c] == [tuple(range(7))]
done("grp.linear.fano-plane")
# proof A: additivity of collineations extended by 0 -> 0
for s in coll:
    img = {x: P7[s[I7[x]]] for x in P7}
    img[(0, 0, 0)] = (0, 0, 0)
    assert all(img[vadd(f2, x, y)] == vadd(f2, img[x], img[y]) for x in img for y in img)
done("grp.linear.fano-plane.proof-a-collineation-is-additive")
assert len(non) == 168 and len({(s[a], s[b], s[c]) for s in coll}) == 168
done("grp.linear.fano-plane.proof-count-ordered-triangles")

# ---------------------------------------------------------------------------------------
# Examples
# ---------------------------------------------------------------------------------------
e1 = (1, 0, 0)
St = [m for m in G3 if act(f2, m, e1) == e1]
assert len(St) == 24
offl = [H7[h] for h in [(1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]]
assert [sorted(name(x) for x in l) for l in offl] == [["001", "010", "011"], ["001", "110", "111"], ["010", "101", "111"], ["011", "101", "110"]]
assert sorted(offl, key=sorted) == sorted([l for l in L7 if e1 not in l], key=sorted)
thr = sorted(sorted(name(x) for x in l) for l in L7 if e1 in l)
assert thr == [["001", "100", "101"], ["010", "100", "110"], ["011", "100", "111"]]


def lp(m):
    return tuple(offl.index(frozenset(act(f2, m, x) for x in l)) for l in offl)


assert len({lp(m) for m in St}) == 24                      # faithful on the four lines: S_4
assert sorted(len(o) for o in orbits(P7, St, lambda m, x: act(f2, m, x))) == [1, 6]
assert sorted(len(o) for o in orbits(L7, St, lambda m, l: frozenset(act(f2, m, x) for x in l))) == [3, 4]
Qf = [m for m in St if all(m[i][j] == int(i == j) for i in (1, 2) for j in (1, 2))]
assert len(Qf) == 4 and all(mm(f2, m, m) == ident(3) for m in Qf)
assert {lp(m) for m in Qf} == {(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}   # the Klein four-group
done("grp.linear.eg-fano-plane-and-a-point-stabiliser")

pt_stab = {x: frozenset(m for m in G3 if act(f2, m, x) == x) for x in P7}
ln_stab = {l: frozenset(m for m in G3 if frozenset(act(f2, m, x) for x in l) == l) for l in L7}
assert len(set(pt_stab.values()) | set(ln_stab.values())) == 14
assert all(len(s) == 24 for s in list(pt_stab.values()) + list(ln_stab.values()))
for g in G3[::5]:
    gi = minv(f2, g)
    for x in P7:
        assert frozenset(mm(f2, mm(f2, g, m), gi) for m in pt_stab[x]) == pt_stab[act(f2, g, x)]
for h, pts in H7.items():
    assert frozenset(transpose_inverse(f2, m) for m in ln_stab[pts]) == pt_stab[h]
l0 = H7[(1, 0, 0)]
off_pts = [x for x in P7 if x not in l0]
assert len(off_pts) == 4
assert len({tuple(off_pts.index(act(f2, m, x)) for x in off_pts) for m in ln_stab[l0]}) == 24
# every subgroup of order 24 is one of the fourteen: such a subgroup contains a Sylow
# 2-subgroup D and an element s of order 3, and is generated by them
elts8 = [p for p in PERMS3 if order(p) in (1, 2, 4)]
el3 = [p for p in PERMS3 if order(p) == 3]
el2 = [p for p in PERMS3 if order(p) == 2]
el4 = [p for p in PERMS3 if order(p) == 4]
sylow2 = set()
for x in el4:
    for y in el2:
        S = closure([x, y], 7)
        if len(S) == 8:
            sylow2.add(frozenset(S))
assert len(sylow2) == 21
order24 = set()
for D in sylow2:
    Dg = list(D)
    gens = [next(p for p in Dg if order(p) == 4), next(p for p in Dg if order(p) == 2 and p not in closure([next(p for p in Dg if order(p) == 4)], 7))]
    assert len(closure(gens, 7)) == 8
    for s in el3:
        S = closure(gens + [s], 7)
        if len(S) == 24:
            order24.add(frozenset(S))
known24 = {frozenset(perm3[m] for m in s) for s in list(pt_stab.values()) + list(ln_stab.values())}
assert order24 == known24 and len(order24) == 14
done("grp.linear.eg-two-classes-of-s4-in-gl3-f2")

assert npoints(3, 3) == 13 and gauss(3, 3, 2) == 13 and len(lines(F[3], 3)) == 13
assert all(len(l) == 4 for l in lines(F[3], 3))
assert all(sum(x in l for l in lines(F[3], 3)) == 4 for x in P13)
P15 = points(f2, 4)
L35 = lines(f2, 4)
assert len(P15) == 15 and len(L35) == 35 == gauss(2, 4, 2) and gauss(2, 4, 3) == 15
assert len(set(hyperplanes(f2, 4).values())) == 15 and all(len(h) == 7 for h in hyperplanes(f2, 4).values())
assert all(sum(x in l for l in L35) == 7 for x in P15)
assert all(sum(l <= h for h in hyperplanes(f2, 4).values()) == 3 for l in L35)
done("grp.linear.eg-small-projective-spaces")

C = ((0, 0, 1), (1, 0, 1), (0, 1, 0))     # columns e_2, e_3, e_1 + e_2
assert mv(f2, C, (1, 0, 0)) == (0, 1, 0) and mv(f2, C, (0, 1, 0)) == (0, 0, 1) and mv(f2, C, (0, 0, 1)) == (1, 1, 0)
seq = [(1, 0, 0)]
for _ in range(7):
    seq.append(mv(f2, C, seq[-1]))
assert [name(x) for x in seq] == ["100", "010", "001", "110", "011", "111", "101", "100"]
assert cyc(perm3[C]) == (7,) and order(perm3[C]) == 7
assert all(cyc(p) == (7,) for p in PERMS3 if order(p) == 7)
done("grp.linear.eg-element-of-order-seven")

A = [[3, 0, -1], [0, 5, -1], [3, 5, 0]]
img = lambda v: [sum(Fraction(A[i][j]) * v[j] for j in range(3)) for i in range(3)]
assert img([1, 0, 0]) == [3, 0, 3] and img([0, 1, 0]) == [0, 5, 5] and img([0, 0, 1]) == [-1, -1, 0]
assert img([1, 1, 1]) == [2, 4, 8]
detA = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
assert detA == 30
assert 1 * (0 - 1) - 0 + 1 * (0 - 1) == -2   # determinant of the matrix with columns (1,0,1), (0,1,1), (1,1,0)
assert Fraction(3, 2) * 1 + Fraction(-1, 2) * 1 == 1 and Fraction(5, 2) - Fraction(1, 2) == 2 and Fraction(3, 2) + Fraction(5, 2) == 4
done("grp.linear.eg-a-map-between-two-frames")

assert collinear(f2, (1, 0, 0), (0, 1, 0), (1, 1, 0)) and not collinear(f2, (1, 0, 0), (0, 1, 0), (0, 0, 1))
assert not any(act3(m, ((1, 0, 0), (0, 1, 0), (1, 1, 0))) == ((1, 0, 0), (0, 1, 0), (0, 0, 1)) for m in G3)
assert sum(act3(m, ((1, 0, 0), (0, 1, 0), (1, 1, 0)))[:2] == ((1, 0, 0), (0, 1, 0)) for m in G3) == 4
done("grp.linear.eg-collinear-points-stay-collinear")

# ---------------------------------------------------------------------------------------
# False statements
# ---------------------------------------------------------------------------------------
assert 168 < 7 * 6 * 5 == 210
done("grp.linear.false-pgl3-three-transitive")
# no equivariant bijection points -> lines: a point stabiliser fixes no line
assert all(not any(all(lperm3[m][i] == i for m in pt_stab[x]) for i in range(7)) for x in P7)
assert all(fixed(perm3[m]) == fixed(lperm3[m]) for m in G3)
done("grp.linear.false-points-and-lines-equivalent")
done("grp.linear.false-same-fixed-points-means-equivalent")
f3 = F[3]
minusI = ((2, 0), (0, 2))
assert det(f3, minusI) == 1 and all(act(f3, minusI, x) == x for x in points(f3, 2))
for q, n in [(2, 2), (3, 2), (2, 3), (3, 3), (4, 3), (5, 2), (4, 2), (7, 3)]:
    f = F[q]
    scal = [c for c in range(1, q) if det(f, tuple(tuple(c if i == j else 0 for j in range(n)) for i in range(n))) == 1]
    assert len(scal) == gcd(n, q - 1)
done("grp.linear.false-sl-faithful-on-points")
assert sum(1 for m in G2 if act(f2, m, (1, 0)) == (1, 0)) == 2 and gl_order(2, 1) == 1
for q, n in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 3)]:
    assert q ** (n - 1) * (q - 1) * gl_order(q, n - 1) > gl_order(q, n - 1)
done("grp.linear.false-point-stabiliser-is-smaller-gl")

# ---------------------------------------------------------------------------------------
# Exercises
# ---------------------------------------------------------------------------------------
L21 = lines(F[4], 3)
assert len(P21) == 21 and len(L21) == 21 and all(len(l) == 5 for l in L21) and all(sum(x in l for l in L21) == 5 for x in P21)
assert npoints(3, 4) == 40 and gauss(3, 4, 2) == 130 and gauss(3, 4, 3) == 40 and npoints(3, 3) == 13
L130 = lines(f3, 4)
P40 = points(f3, 4)
assert len(L130) == 130 and sum(1 for x in P40 for l in L130 if x in l) == 520 == 40 * 13 == 130 * 4
flags = [(x, l, h) for x in P15 for l in L35 if x in l for h in set(hyperplanes(f2, 4).values()) if l <= h]
assert len(flags) == 315 == 15 * 7 * 3 == 20160 // 64
done("x.grp.linear.projective-space.01")

Pm = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
assert mv(f2, Pm, (1, 0, 0)) == (0, 1, 0) and mv(f2, Pm, (0, 1, 0)) == (0, 0, 1) and mv(f2, Pm, (0, 0, 1)) == (1, 0, 0)
assert [x for x in P7 if act(f2, Pm, x) == x] == [(1, 1, 1)]
H13 = hyperplanes(f3, 3)
for m, nfix in [(((1, 0, 0), (0, 1, 0), (0, 0, 2)), 5), (((1, 1, 0), (0, 1, 0), (0, 0, 1)), 4),
                (((1, 1, 0), (0, 1, 1), (0, 0, 1)), 1), (((0, 2, 0), (1, 0, 0), (0, 0, 1)), 1)]:
    assert det(f3, m) != 0 and sum(act(f3, m, x) == x for x in P13) == nfix
    assert sum(frozenset(act(f3, m, x) for x in pts) == pts for pts in H13.values()) == nfix
assert [x for x in P13 if act(f3, ((1, 1, 0), (0, 1, 1), (0, 0, 1)), x) == x] == [(1, 0, 0)]
assert [x for x in P13 if act(f3, ((0, 2, 0), (1, 0, 0), (0, 0, 1)), x) == x] == [(0, 0, 1)]
assert fixed(perm3[C]) == 0 and fixed(lperm3[C]) == 0 and fixed(lperm3[Pm]) == 1
done("x.grp.linear.projective-space.02")
done("x.grp.linear.projective-space.03", "(the stabiliser of the standard frame is checked under grp.linear.projective-frames)")

assert 13 * 12 * 9 * 4 == 5616 == gl_order(3, 3) // 2 == count_frames(f3, 3)
e = ident(3)
fix3 = {tuple(act(f3, m, x) for x in P13) for m in GL33 if all(act(f3, m, x) == x for x in e)}
assert len(fix3) == 4
tgt = (1, 1, 2)
hit = {tuple(act(f3, m, x) for x in P13) for m in GL33 if all(act(f3, m, x) == x for x in e) and act(f3, m, (1, 1, 1)) == tgt}
assert len(hit) == 1 and tuple(act(f3, ((1, 0, 0), (0, 1, 0), (0, 0, 2)), x) for x in P13) in hit
assert 15 * 14 * 12 * 8 * 1 == 20160 == count_frames(f2, 4)
done("x.grp.linear.projective-space.04")

for q, n, grp in [(2, 3, G3), (3, 3, GL33), (2, 4, GL42)]:
    f = F[q]
    e1_ = ident(n)[0]
    Ps = points(f, n)
    Ls = lines(f, n)
    Pst = [m for m in grp if act(f, m, e1_) == e1_]
    gens = Pst if len(Pst) < 1000 else Pst[::3]
    rest = [x for x in Ps if x != e1_]
    lact = lambda m, l: frozenset(act(f, m, x) for x in l)
    assert len(orbits(rest, gens, lambda m, x: act(f, m, x))) == 1                    # (a)
    assert len(orbits([l for l in Ls if e1_ in l], gens, lact)) == 1                  # (b)
    assert len(orbits([l for l in Ls if e1_ not in l], gens, lact)) == 1              # (c)
    po = orbits(list(permutations(rest, 2)), gens, lambda m, t: (act(f, m, t[0]), act(f, m, t[1])))
    assert len(po) == 2                                                               # (d) not 2-transitive
    assert sorted(len(o) for o in po) == sorted([len(rest) * (q - 1), len(rest) * (len(rest) - q)])
done("x.grp.linear.projective-space.05", "(instances only) GL_3(F_2), GL_3(F_3), GL_4(F_2); part (e) is checked under grp.linear.point-stabiliser-structure")

for q, grp in [(2, G3), (3, GL33)]:
    f = F[q]
    Ps = points(f, 3)
    ln = span_pts(f, [(1, 0, 0), (0, 1, 0)])
    sp = [m for m in grp if act(f, m, (1, 0, 0)) == (1, 0, 0)]
    sl_ = [m for m in grp if frozenset(act(f, m, x) for x in ln) == ln]
    sf = [m for m in sp if m in set(sl_)]
    assert len(sp) == len(sl_) == q ** 3 * (q - 1) ** 3 * (q + 1) and len(sf) == q ** 3 * (q - 1) ** 3
    assert all(m[1][0] == m[2][0] == m[2][1] == 0 for m in sf)
    assert len(grp) // len(sf) == (q * q + q + 1) * (q + 1)
assert 3 ** 3 * 2 ** 3 * 4 == 864 and 27 * 8 == 216 and 11232 // 216 == 52 and 11232 // 864 == 13
done("x.grp.linear.projective-space.06", "(instances only: q = 2, 3)")

m_t = ((1, 1, 0), (0, 1, 0), (0, 1, 1))
m_c = ((1, 1, 1), (0, 1, 1), (0, 0, 1))
assert [m for m in St if lp(m) == (1, 0, 2, 3)] == [m_t]
assert [m for m in St if lp(m) == (1, 2, 3, 0)] == [m_c]
done("x.grp.linear.projective-space.07")

from collections import Counter
census = Counter((order(p), cyc(p)) for p in PERMS3)
assert census == {(1, (1,) * 7): 1, (2, (2, 2, 1, 1, 1)): 21, (3, (3, 3, 1)): 56, (4, (4, 2, 1)): 42, (7, (7,)): 48}
assert Counter(fixed(p) for p in PERMS3) == {7: 1, 3: 21, 1: 98, 0: 48}
J = ((1, 1, 0), (0, 1, 1), (0, 0, 1))
assert sum(1 for m in G3 if mm(f2, m, J) == mm(f2, J, m)) == 4 and order(perm3[J]) == 4
assert sum(1 for m in G3 if mm(f2, m, C) == mm(f2, C, m)) == 7
# x^7 - 1 = (x + 1)(x^3 + x + 1)(x^3 + x^2 + 1) over F_2


def polymul2(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] ^= x & y
    return r


assert polymul2(polymul2([1, 1], [1, 1, 0, 1]), [1, 0, 1, 1]) == [1, 0, 0, 0, 0, 0, 0, 1]
assert not any(pmul(s, u) == pmul(u, s) for s in el3 for u in el2)
done("x.grp.linear.projective-space.09")
assert sum(fixed(p) for p in PERMS3) == 168 and sum(fixed(p) ** 2 for p in PERMS3) == 336
assert 7 + 21 * 3 + 98 == 168 and 49 + 21 * 9 + 98 == 336
done("x.grp.linear.projective-space.08")

assert all(sign(p) == 1 for p in PERMS3)
assert any(sign(perm_of(f2, m, P3, {x: i for i, x in enumerate(P3)})) == -1 for m in G2)
I13 = {x: i for i, x in enumerate(P13)}
assert all(sign(perm_of(f3, m, P13, I13)) == 1 for m in gl_gens(f3, 3))
assert cyc(perm_of(f3, ((1, 0, 0), (0, 1, 0), (0, 0, 2)), P13, I13)) == (2, 2, 2, 2, 1, 1, 1, 1, 1)
assert cyc(perm_of(f3, E(f3, 3, 0, 1, 1), P13, I13)) == (3, 3, 3, 1, 1, 1, 1)
assert all(cyc(perm3[g]) == (2, 2, 1, 1, 1) for g in sl_gens(f2, 3))
I40 = {x: i for i, x in enumerate(P40)}
d4 = perm_of(f3, ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 2)), P40, I40)
assert cyc(d4) == (2,) * 13 + (1,) * 14 and sign(d4) == -1
done("x.grp.linear.projective-space.10")
done("x.grp.linear.projective-space.11", "(the witness is checked under grp.linear.eg-collinear-points-stay-collinear)")
done("x.grp.linear.projective-space.12", "(the count is checked under grp.linear.fano-plane.proof-count-ordered-triangles)")

# 13: transvections of direction x; conjugates under SL_n fill out all transvections
for q, n, grp in [(2, 3, G3), (3, 3, GL33), (5, 2, GL25)]:
    f = F[q]
    I = ident(n)
    alltr = set()
    for m in grp:
        N = tuple(tuple(f.add[m[i][j]][f.neg[1] if i == j else 0] for j in range(n)) for i in range(n))
        if m != I and rank(f, N) == 1 and not any(any(r) for r in mm(f, N, N)):
            alltr.add(m)
    assert len(alltr) == (q ** n - 1) * (q ** (n - 1) - 1) // (q - 1)
    Qx = [m for m in alltr if all(m[i][j] == int(i == j) for i in range(1, n) for j in range(n))]
    assert len(Qx) == q ** (n - 1) - 1
    conj = set()
    for g in grp:
        if det(f, g) == 1:
            gi = minv(f, g)
            conj |= {mm(f, mm(f, g, t), gi) for t in Qx}
    assert conj == alltr
done("x.grp.linear.projective-space.13", "(instances only) GL_3(F_2), GL_3(F_3), GL_2(F_5)")

# 14: lines of P^3
l0 = span_pts(f2, [(1, 0, 0, 0), (0, 1, 0, 0)])
Sl = [m for m in GL42 if frozenset(act(f2, m, x) for x in l0) == l0]
assert len(Sl) * 35 == 20160 and len(Sl) == 576
lo = orbits(L35, Sl[::5], lambda m, l: frozenset(act(f2, m, x) for x in l))
assert sorted(len(o) for o in lo) == [1, 16, 18]
for o in lo:
    kinds = {len(l & l0) for l in o}
    assert kinds == ({2 + 1} if len(o) == 1 else {1} if len(o) == 18 else {0})
for q in [2, 3]:
    f = F[q]
    Ls = L35 if q == 2 else L130
    base = span_pts(f, [(1, 0, 0, 0), (0, 1, 0, 0)])
    gens = [E(f, 4, i, j, 1) for i in range(4) for j in range(4) if i != j and not (i >= 2 and j < 2)]
    gens += [tuple(tuple((d if r == k else 1) if r == s else 0 for s in range(4)) for r in range(4)) for k in range(4) for d in range(2, q)]
    assert all(frozenset(act(f, m, x) for x in base) == base for m in gens)
    lo = orbits(Ls, gens, lambda m, l: frozenset(act(f, m, x) for x in l))
    assert sorted(len(o) for o in lo) == sorted([1, q ** 4, q * (q + 1) ** 2])
    assert len(Ls) == (q * q + 1) * (q * q + q + 1) == 1 + q ** 4 + q * (q + 1) ** 2
for q in [2, 3, 4, 5, 7, 8, 9, 11, 13]:
    tot = (q * q + 1) * (q * q + q + 1)
    for b in (1 + q ** 4, 1 + q * (q + 1) ** 2, tot - q ** 4, tot - q * (q + 1) ** 2):
        assert b == tot or b == 1 or tot % b != 0 or b in (tot,)
    assert tot % (1 + q ** 4) != 0 and tot % (1 + q * (q + 1) ** 2) != 0
assert 1 + 3 * 4 + 3 * 6 + 4 == 35   # 3-subsets of a 7-set by size of intersection with a fixed one
done("x.grp.linear.projective-space.14", "(instances only: orbits for q = 2, 3; divisibility for nine values of q)")

# 15: the Frobenius map on P^2(F_4)
f4 = F[4]
sq = lambda v: tuple(f4.mul[a][a] for a in v)
I21 = {x: i for i, x in enumerate(P21)}
frob = tuple(I21[norm(f4, sq(x))] for x in P21)
assert sorted(frob) == list(range(21))
L21i = {frozenset(I21[x] for x in l) for l in L21}
assert all(frozenset(frob[i] for i in l) in L21i for l in L21i)
assert all(frob[I21[x]] == I21[x] for x in std_frame(f4, 3))
W, W2 = 2, 3
assert f4.mul[W][W] == W2 and frob[I21[(1, W, 0)]] == I21[(1, W2, 0)] != I21[(1, W, 0)]
assert fixed(frob) == 7        # the points with coordinates in F_2
from sympy.combinatorics import Permutation, PermutationGroup
pg = PermutationGroup([Permutation(list(perm_of(f4, m, P21, I21))) for m in gl_gens(f4, 3)])
assert pg.order() == 60480 and not pg.contains(Permutation(list(frob)))
assert PermutationGroup(pg.generators + [Permutation(list(frob))]).order() == 120960
done("x.grp.linear.projective-space.15")

# 16: a point stabiliser is a maximal subgroup (GL_3(F_2), and SL_2(F_5) acting on 6 points)
stp = [perm3[m] for m in St]
gens_st = [perm3[m_t], perm3[m_c]]
assert closure(gens_st, 7) == set(stp)
for p in PERMS3 - set(stp):
    assert len(closure(gens_st + [p], 7)) == 168
done("x.grp.linear.projective-space.16", "(instance only: GL_3(F_2))")

# 17: every subgroup has as many orbits on points as on lines
subs = [closure([p], 7) for p in PERMS3] + [set(stp)] + [set(S) for S in list(sylow2)[:5]]
p2l = {perm3[m]: lperm3[m] for m in G3}
for S in subs:
    op = orbits(range(7), list(S), lambda g, i: g[i])
    ol = orbits(range(7), [p2l[g] for g in S], lambda g, i: g[i])
    assert len(op) == len(ol)
assert sorted(len(o) for o in orbits(range(7), stp, lambda g, i: g[i])) == [1, 6]
assert sorted(len(o) for o in orbits(range(7), [p2l[g] for g in stp], lambda g, i: g[i])) == [3, 4]
done("x.grp.linear.projective-space.17", "(instances only: subgroups of GL_3(F_2))")

# 18: flags and Sylow 2-subgroups of GL_3(F_2)
U = [m for m in G3 if all(m[i][j] == 0 for i in range(3) for j in range(i))]
assert len(U) == 8 and 168 // 8 == 21
assert [x for x in P7 if all(act(f2, m, x) == x for m in U)] == [(1, 0, 0)]
assert [sorted(l) for l in L7 if all(frozenset(act(f2, m, x) for x in l) == l for m in U)] == [sorted(span_pts(f2, [(1, 0, 0), (0, 1, 0)]))]
Up = frozenset(perm3[m] for m in U)
assert Up in sylow2 and len(sylow2) == 21
assert Counter(order(p) for p in Up) == {1: 1, 2: 5, 4: 2}    # the element orders of D_4
flags7 = [(x, l) for x in P7 for l in L7 if x in l]
assert len(flags7) == 21
fl_stab = {frozenset(perm3[m] for m in G3 if act(f2, m, x) == x and frozenset(act(f2, m, y) for y in l) == l) for x, l in flags7}
assert fl_stab == sylow2
done("x.grp.linear.projective-space.18")

# Steiner systems on seven labelled points (Exercise 19): 30 of them, one orbit under S_7, two under A_7
trip = [frozenset(t) for t in combinations(range(7), 3)]
found = []


def search(chosen, covered):
    if len(chosen) == 7:
        found.append(frozenset(chosen))
        return
    pair = next(p for p in combinations(range(7), 2) if frozenset(p) not in covered)
    for t in trip:
        if set(pair) <= t:
            new = {frozenset(p) for p in combinations(sorted(t), 2)}
            if not (new & covered):
                search(chosen + [t], covered | new)


search([], frozenset())
assert len(found) == 30 == factorial(7) // 168 and len(set(found)) == 30
std = frozenset(lines_idx)
assert std in found
img_of = lambda s, pl: frozenset(frozenset(s[i] for i in t) for t in pl)
assert {img_of(s, std) for s in permutations(range(7))} == set(found)
even_orbit = {img_of(s, std) for s in permutations(range(7)) if sign(s) == 1}
assert len(even_orbit) == 15
done("x.grp.linear.projective-space.19")
