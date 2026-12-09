"""Checks of the concrete claims in 08-borel-and-bruhat.md.

Run from the cluster directory: python3 checks/borel_and_bruhat.py
Plain Python. Fields are built with exact arithmetic as in the cluster's conventions:
F_p as integers mod p and F_4 = F_2[w]/(w^2 + w + 1), an element being stored as the
integer whose base-2 digits (lowest first) are its coefficients, so w is 2 and w + 1 is 3.
A matrix is a tuple of rows and acts on column vectors on the left. Indices in this file
start at 0; the lesson's start at 1. A permutation w is the tuple (w(0), ..., w(n-1)) and
its permutation matrix P_w has its 1s at the places (w(j), j), so that P_w e_j = e_w(j).
A subspace is stored as the frozenset of its vectors, a complete flag as the tuple of its
subspaces of dimensions 1, ..., n-1.
"""
from itertools import product, permutations
from math import factorial
import random

random.seed(8)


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


FLD = {2: Field(2), 3: Field(3), 5: Field(5), 4: Field(2, 2, [1, 1])}


def done(unit):
    print("ok", unit)


def dot(f, u, v):
    s = 0
    for a, b in zip(u, v):
        s = f.add[s][f.mul[a][b]]
    return s


def mm(f, a, b):
    cols = list(zip(*b))
    if f.k == 1:
        p = f.p
        n = len(a)
        if n == 2:
            return tuple(tuple((r[0] * c[0] + r[1] * c[1]) % p for c in cols) for r in a)
        if n == 3:
            return tuple(tuple((r[0] * c[0] + r[1] * c[1] + r[2] * c[2]) % p for c in cols) for r in a)
        if n == 4:
            return tuple(tuple((r[0] * c[0] + r[1] * c[1] + r[2] * c[2] + r[3] * c[3]) % p for c in cols) for r in a)
        return tuple(tuple(sum(x * y for x, y in zip(r, c)) % p for c in cols) for r in a)
    return tuple(tuple(dot(f, r, c) for c in cols) for r in a)


def mv(f, m, v):
    return tuple(dot(f, r, v) for r in m)


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def rank(f, rows, ncol):
    rows = [list(r) for r in rows]
    rk = 0
    for c in range(ncol):
        pv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if pv is None:
            continue
        rows[rk], rows[pv] = rows[pv], rows[rk]
        iv = f.inv[rows[rk][c]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                t = f.neg[f.mul[rows[i][c]][iv]]
                rows[i] = [f.add[x][f.mul[t][y]] for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def det(f, m):
    n = len(m)
    tot = 0
    for s in permutations(range(n)):
        term = 1
        for i in range(n):
            term = f.mul[term][m[i][s[i]]]
        if inv_count(s) % 2:
            term = f.neg[term]
        tot = f.add[tot][term]
    return tot


def inv_count(w):
    return sum(1 for i in range(len(w)) for j in range(i + 1, len(w)) if w[i] > w[j])


def pinv(w):
    r = [0] * len(w)
    for j, x in enumerate(w):
        r[x] = j
    return tuple(r)


def pmul_perm(a, b):  # (ab)(j) = a(b(j))
    return tuple(a[b[j]] for j in range(len(a)))


def pmat(w):
    n = len(w)
    return tuple(tuple(int(w[j] == i) for j in range(n)) for i in range(n))


def elem(f, n, i, j, c):
    return tuple(tuple(1 if r == s else (c if (r, s) == (i, j) else 0) for s in range(n)) for r in range(n))


def diag(ts):
    n = len(ts)
    return tuple(tuple(ts[i] if i == j else 0 for j in range(n)) for i in range(n))


def gl(f, n):
    out = []
    for e in product(range(f.q), repeat=n * n):
        m = tuple(tuple(e[i * n:(i + 1) * n]) for i in range(n))
        if rank(f, m, n) == n:
            out.append(m)
    return out


def inverse(f, m):
    n = len(m)
    a = [list(m[i]) + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        pv = next(i for i in range(c, n) if a[i][c])
        a[c], a[pv] = a[pv], a[c]
        iv = f.inv[a[c][c]]
        a[c] = [f.mul[iv][x] for x in a[c]]
        for i in range(n):
            if i != c and a[i][c]:
                t = f.neg[a[i][c]]
                a[i] = [f.add[x][f.mul[t][y]] for x, y in zip(a[i], a[c])]
    return tuple(tuple(r[n:]) for r in a)


def conj_into(f, g, gens, S):
    """is g x g^-1 in S for every x in gens?"""
    gi = inverse(f, g)
    return all(mm(f, mm(f, g, x), gi) in S for x in gens)


def upper(m):
    return all(m[i][j] == 0 for i in range(len(m)) for j in range(i))


def unitri(m):
    return upper(m) and all(m[i][i] == 1 for i in range(len(m)))


def isdiag(m):
    return all(m[i][j] == 0 for i in range(len(m)) for j in range(len(m)) if i != j)


def monomial(m):
    n = len(m)
    return all(sum(1 for x in r if x) == 1 for r in m) and all(sum(1 for r in m if r[j]) == 1 for j in range(n))


def corner_rank(f, g, i, j):
    """rank of the block in rows i..n-1 and columns 0..j-1 (j columns)."""
    if j == 0 or i >= len(g):
        return 0
    return rank(f, [r[:j] for r in g[i:]], j)


def cell_by_ranks(f, g):
    n = len(g)
    w = []
    for j in range(1, n + 1):
        w.append(max(i for i in range(n) if corner_rank(f, g, i, j) - corner_rank(f, g, i, j - 1) == 1))
    return tuple(w)


def reduce_bruhat(f, g):
    """The algorithm of the existence proof. Returns (u, w, d, c) with
    g = u P_w d c, u a product of E_(i,w(j)) with i < w(j) and w^-1(i) > j,
    d diagonal, c upper unitriangular."""
    n = len(g)
    m = g
    w = [None] * n
    left = ident(n)   # left * g * right = m throughout
    right = ident(n)
    for j in range(n):
        assert all(m[w[k]][j] == 0 for k in range(j))
        r = max(i for i in range(n) if m[i][j])
        assert r not in w[:j]
        w[j] = r
        for i in range(r):
            if m[i][j]:
                assert i not in w[:j]
                e = elem(f, n, i, r, f.neg[f.mul[m[i][j]][f.inv[m[r][j]]]])
                m = mm(f, e, m)
                left = mm(f, e, left)
        for l in range(j + 1, n):
            if m[r][l]:
                e = elem(f, n, j, l, f.neg[f.mul[m[r][l]][f.inv[m[r][j]]]])
                m = mm(f, m, e)
                right = mm(f, right, e)
    w = tuple(w)
    assert monomial(m)
    d = diag([m[w[j]][j] for j in range(n)])
    assert mm(f, pmat(w), d) == m
    u = inverse(f, left)
    c = inverse(f, right)
    assert unitri(u) and unitri(c)
    assert mm(f, mm(f, u, pmat(w)), mm(f, d, c)) == g
    return u, w, d, c


def in_Uw(m, w):
    """u in U with u_kl = 0 for k < l unless w^-1(k) > w^-1(l)."""
    wi = pinv(w)
    n = len(m)
    return unitri(m) and all(m[k][l] == 0 for k in range(n) for l in range(k + 1, n) if wi[k] < wi[l])


def span(f, vecs, n):
    sp = {tuple([0] * n)}
    for v in vecs:
        new = set()
        for c in range(f.q):
            cv = tuple(f.mul[c][x] for x in v)
            for s in sp:
                new.add(tuple(f.add[a][b] for a, b in zip(s, cv)))
        sp = new
    return frozenset(sp)


def flag_of(f, g):
    n = len(g)
    cols = list(zip(*g))
    return tuple(span(f, cols[:k], n) for k in range(1, n))


def qint(q, i):
    return sum(q ** k for k in range(i))


def flag_number(q, n):
    r = 1
    for i in range(1, n + 1):
        r *= qint(q, i)
    return r


def order_gl(q, n):
    r = 1
    for i in range(n):
        r *= q ** n - q ** i
    return r


class Grp:
    def __init__(self, q, n):
        self.q, self.n, self.f = q, n, FLD[q]
        f = self.f
        self.G = gl(f, n)
        assert len(self.G) == order_gl(q, n)
        self.B = [g for g in self.G if upper(g)]
        self.U = [g for g in self.B if unitri(g)]
        self.T = [g for g in self.B if isdiag(g)]
        self.N = [g for g in self.G if monomial(g)]
        self.W = list(permutations(range(n)))
        self.cell = {g: cell_by_ranks(f, g) for g in self.G}
        self.cells = {w: [] for w in self.W}
        for g, w in self.cell.items():
            self.cells[w].append(g)
        self.NN = n * (n - 1) // 2
        # generators of B: elementary matrices and diagonal matrices
        self.Bgens = [elem(f, n, i, j, c) for i in range(n) for j in range(i + 1, n) for c in range(1, q)] + self.T
        self.Ugens = [elem(f, n, i, j, c) for i in range(n) for j in range(i + 1, n) for c in range(1, q)]
        self.flag = {g: flag_of(f, g) for g in self.G}
        self.std = self.flag[ident(n)]


GROUPS = {}
for (q, n) in [(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (2, 4)]:
    GROUPS[(q, n)] = Grp(q, n)

# ---------------------------------------------------------------- the pair
for q, sizeB, small, big in [(2, 2, 2, 4), (3, 12, 12, 36)]:
    X = GROUPS[(q, 2)]
    f = X.f
    w = pmat((1, 0))
    assert len(X.B) == sizeB
    BwB = {mm(f, mm(f, b, w), c) for b in X.B for c in X.B}
    assert len(BwB) == big and len(X.B) == small and len(X.G) == small + big
    assert BwB == {g for g in X.G if g[1][0] != 0}
    assert set(X.B) == {g for g in X.G if g[1][0] == 0}
    # each element of BwB is b w c in |T| ways, and u w c in one way
    count = {}
    for b in X.B:
        for c in X.B:
            g = mm(f, mm(f, b, w), c)
            count[g] = count.get(g, 0) + 1
    assert set(count.values()) == {(q - 1) ** 2}
    assert len({mm(f, mm(f, u, w), c) for u in X.U for c in X.B}) == len(X.U) * len(X.B) == big
done("grp.linear.pair-double-cosets-in-gl2-f2-and-gl2-f3")

# ---------------------------------------------------------------- borel-subgroup
for (q, n), X in GROUPS.items():
    f = X.f
    assert len(X.B) == (q - 1) ** n * q ** X.NN
    assert len(X.U) == q ** X.NN and len(X.T) == (q - 1) ** n
    # B is the stabiliser of the standard flag, computed from the subspaces themselves
    stab = [g for g in X.G if X.flag[g] == X.std]
    assert set(stab) == set(X.B)
    # B = U T with unique factors
    assert len({mm(f, u, t) for u in X.U for t in X.T}) == len(X.B)
    if len(X.G) <= 600:
        Uset = set(X.U)
        assert all(mm(f, mm(f, b, u), inverse(f, b)) in Uset for b in X.B for u in X.U)
done("grp.linear.borel-subgroup (seven groups)")

# ---------------------------------------------------------------- flag-action
for (q, n), X in GROUPS.items():
    f = X.f
    flags_from_G = set(X.flag.values())
    # all complete flags, found without the group: chains of subspaces
    vecs = [v for v in product(range(f.q), repeat=n) if any(v)]
    subs = {k: set() for k in range(1, n)}
    for k in range(1, n):
        for tup in product(vecs, repeat=k):
            s = span(f, tup, n)
            if len(s) == f.q ** k:
                subs[k].add(s)
    chains = [(s,) for s in subs[1]]
    for k in range(2, n):
        chains = [c + (s,) for c in chains for s in subs[k] if c[-1] < s]
    assert set(chains) == flags_from_G
    assert len(chains) == flag_number(q, n) == len(X.G) // len(X.B)
    X.flags = flags_from_G
assert flag_number(2, 3) == 21 and flag_number(3, 3) == 52 and flag_number(2, 4) == 315
assert [flag_number(q, 2) for q in (2, 3, 4, 5)] == [3, 4, 5, 6]
done("grp.linear.flag-action (seven groups)")

# ---------------------------------------------------------------- monomial-group
for (q, n), X in GROUPS.items():
    f = X.f
    assert len(X.N) == (q - 1) ** n * factorial(n)
    assert {mm(f, t, pmat(w)) for t in X.T for w in X.W} == set(X.N)
    assert set(X.N) & set(X.B) == set(X.T)
    Tset = set(X.T)
    norm = [g for g in X.G if conj_into(f, g, X.T, Tset)]
    cent = [g for g in X.G if all(mm(f, g, t) == mm(f, t, g) for t in X.T)]
    if q >= 3:
        assert set(norm) == set(X.N) and set(cent) == Tset
    else:
        assert len(X.T) == 1 and len(norm) == len(X.G) and len(X.N) == factorial(n) < len(X.G)
    # P_w diag(t) P_w^-1 = diag(t_(w^-1(k)))
    for w in X.W:
        wi = pinv(w)
        for t in X.T:
            ts = [t[i][i] for i in range(n)]
            assert mm(f, mm(f, pmat(w), t), pmat(pinv(w))) == diag([ts[wi[k]] for k in range(n)])
    for a in X.W:
        for b in X.W:
            assert mm(f, pmat(a), pmat(b)) == pmat(pmul_perm(a, b))
    # N is not normal in G
    Nset = set(X.N)
    e = elem(f, n, 0, 1, 1)
    assert any(mm(f, mm(f, e, m), inverse(f, e)) not in Nset for m in X.N)
done("grp.linear.monomial-group, grp.linear.false-normaliser-of-torus-over-f2, x.grp.linear.borel-and-bruhat.12")

# ---------------------------------------------------------------- bruhat-gl2
for q in (2, 3, 4, 5):
    X = GROUPS[(q, 2)]
    f = X.f
    w = pmat((1, 0))
    for g in X.G:
        (a, b), (c, d) = g
        if c == 0:
            assert X.cell[g] == (0, 1) and g in X.B
        else:
            assert X.cell[g] == (1, 0)
            x = f.mul[a][f.inv[c]]
            s = f.add[b][f.neg[f.mul[f.mul[a][d]][f.inv[c]]]]
            dt = f.add[f.mul[a][d]][f.neg[f.mul[b][c]]]
            assert s == f.neg[f.mul[dt][f.inv[c]]]
            u = ((1, x), (0, 1))
            bb = ((c, d), (0, s))
            assert mm(f, mm(f, u, w), bb) == g
            sols = [(u2, b2) for u2 in X.U for b2 in X.B if mm(f, mm(f, u2, w), b2) == g]
            assert sols == [(u, bb)]
    assert len(X.cells[(1, 0)]) == q * len(X.B)
done("grp.linear.bruhat-gl2 (q = 2, 3, 4, 5)")

# ---------------------------------------------------------------- bruhat, normal form, cell size
for (q, n), X in GROUPS.items():
    f = X.f
    Bset = set(X.B)
    for g in X.G if len(X.G) < 1000 else X.G[::4]:
        u, w, d, c = reduce_bruhat(f, g)
        assert w == X.cell[g]          # the algorithm and the corner ranks give the same permutation
        assert in_Uw(u, w)             # the left factor lies in U_w
    # corner ranks of a permutation matrix
    for w in X.W:
        P = pmat(w)
        assert X.cell[P] == w
        for i in range(n):
            for j in range(n + 1):
                assert corner_rank(f, P, i, j) == sum(1 for k in range(j) if w[k] >= i)
    # brute-force double cosets
    for w in X.W:
        P = pmat(w)
        bP = [mm(f, b, P) for b in X.B]
        dc = {mm(f, x, c) for x in bP for c in X.B}
        assert dc == set(X.cells[w])
        assert len(dc) == q ** inv_count(w) * len(X.B)
        # normal form: u P_w b with u in U_w, all different
        Uw = [u for u in X.U if in_Uw(u, w)]
        assert len(Uw) == q ** inv_count(w)
        uP = [mm(f, u, P) for u in Uw]
        nf = {mm(f, x, b) for x in uP for b in X.B}
        assert nf == dc and len(nf) == len(Uw) * len(X.B)
        # U_w is U meet P_w U^- P_w^-1
        Pi = pmat(pinv(w))
        assert set(Uw) == {u for u in X.U if unitri(tuple(zip(*mm(f, mm(f, Pi, u), P))))}
        # B meet P_w B P_w^-1
        wi = pinv(w)
        inter = [b for b in X.B if mm(f, mm(f, Pi, b), P) in Bset]
        assert len(inter) == (q - 1) ** n * q ** (X.NN - inv_count(w))
        assert set(inter) == {b for b in X.B if all(b[k][l] == 0 for k in range(n) for l in range(k + 1, n) if wi[k] > wi[l])}
        assert len(dc) == len(X.B) ** 2 // len(inter)
        assert inv_count(w) == inv_count(pinv(w))
    assert sum(len(v) for v in X.cells.values()) == len(X.G)
    assert sum(q ** inv_count(w) for w in X.W) == flag_number(q, n)
# samples in groups too large to list
for q, n in [(5, 3), (3, 4), (2, 5), (4, 3), (5, 4)]:
    f = FLD[q]
    tested = 0
    while tested < 150:
        g = tuple(tuple(random.randrange(q) for _ in range(n)) for _ in range(n))
        if rank(f, g, n) < n:
            continue
        tested += 1
        u, w, d, c = reduce_bruhat(f, g)
        assert w == cell_by_ranks(f, g) and in_Uw(u, w)
        # the corner ranks do not change under B on either side
        b1 = mm(f, diag([random.randrange(1, q) for _ in range(n)]), tuple(tuple(1 if i == j else (random.randrange(q) if i < j else 0) for j in range(n)) for i in range(n)))
        b2 = mm(f, diag([random.randrange(1, q) for _ in range(n)]), tuple(tuple(1 if i == j else (random.randrange(q) if i < j else 0) for j in range(n)) for i in range(n)))
        h = mm(f, mm(f, b1, g), b2)
        assert all(corner_rank(f, h, i, j) == corner_rank(f, g, i, j) for i in range(n) for j in range(n + 1))
# the polynomial identity: sum of x^inv(w) = product of (1 + x + ... + x^(i-1)), n <= 6
for n in range(1, 7):
    lhs = [0] * (n * (n - 1) // 2 + 1)
    for w in permutations(range(n)):
        lhs[inv_count(w)] += 1
    rhs = [1]
    for i in range(1, n + 1):
        new = [0] * (len(rhs) + i - 1)
        for a, x in enumerate(rhs):
            for b in range(i):
                new[a + b] += x
        rhs = new
    assert lhs == rhs
    if n == 3:
        assert lhs == [1, 2, 2, 1]
    if n == 4:
        assert lhs == [1, 3, 5, 6, 5, 3, 1]
done("grp.linear.bruhat (all of seven groups; samples in five larger ones)")
done("grp.linear.bruhat-normal-form (seven groups)")
done("grp.linear.bruhat-cell-size (seven groups; the polynomial identity for n <= 6)")

# ---------------------------------------------------------------- relative position of two flags
def subspace_meet_dim(f, a, b):
    k = len(a & b)
    d = 0
    while f.q ** d < k:
        d += 1
    assert f.q ** d == k
    return d


for (q, n) in [(2, 2), (3, 2), (5, 2), (2, 3), (3, 3), (2, 4)]:
    X = GROUPS[(q, n)]
    f = X.f
    full = frozenset(product(range(q), repeat=n))
    zero = frozenset([tuple([0] * n)])
    V = (zero,) + X.std + (full,)
    Gs = X.G if len(X.G) < 1000 else random.sample(X.G, 400)
    for g in Gs:
        Wf = (zero,) + X.flag[g] + (full,)
        w = X.cell[g]
        sigma = []
        for j in range(1, n + 1):
            # least i with V_i meet W_j not inside W_(j-1)
            i = min(i for i in range(1, n + 1) if not (V[i] & Wf[j]) <= Wf[j - 1])
            sigma.append(i - 1)
        assert tuple(sigma) == w
        for i in range(0, n + 1):
            for j in range(0, n + 1):
                dm = subspace_meet_dim(f, V[i], Wf[j])
                assert dm == j - corner_rank(f, g, i, j)          # rows i+1..n in the lesson's numbering
                assert dm == sum(1 for k in range(j) if w[k] < i)
    # a general pair (a V, c V) has the permutation of a^-1 c: test on random pairs
    for _ in range(60):
        a, c = random.choice(X.G), random.choice(X.G)
        Va = (zero,) + X.flag[a] + (full,)
        Wc = (zero,) + X.flag[c] + (full,)
        sigma = tuple(min(i for i in range(1, n + 1) if not (Va[i] & Wc[j]) <= Wc[j - 1]) - 1 for j in range(1, n + 1))
        assert sigma == X.cell[mm(f, inverse(f, a), c)]
done("grp.linear.bruhat.proof-relative-position-of-two-flags (six groups)")

# ---------------------------------------------------------------- the multiplication rule
def cells_met(X, s, w):
    f = X.f
    Ps, Pw = pmat(s), pmat(w)
    return {X.cell[mm(f, mm(f, Ps, b), Pw)] for b in X.B}


def simple(n, i):
    s = list(range(n))
    s[i], s[i + 1] = s[i + 1], s[i]
    return tuple(s)


for (q, n), X in GROUPS.items():
    f = X.f
    for i in range(n - 1):
        s = simple(n, i)
        for w in X.W:
            sw = pmul_perm(s, w)
            wi = pinv(w)
            met = cells_met(X, s, w)
            if wi[i] < wi[i + 1]:
                assert inv_count(sw) == inv_count(w) + 1 and met == {sw}
            else:
                assert inv_count(sw) == inv_count(w) - 1 and met == {sw, w}
        assert cells_met(X, s, s) == {tuple(range(n)), s}
        # B' = B meet sBs: b_(i,i+1) = 0; and B = X B'
        Ps = pmat(s)
        Bset = set(X.B)
        Bp = [b for b in X.B if mm(f, mm(f, Ps, b), Ps) in Bset]
        assert set(Bp) == {b for b in X.B if b[i][i + 1] == 0}
        assert {mm(f, elem(f, n, i, i + 1, c), b) for c in range(q) for b in Bp} == Bset
        for c in range(1, q):
            ci = f.inv[c]
            dts = [1] * n
            dts[i], dts[i + 1] = c, f.neg[ci]
            dc = [list(r) for r in diag(dts)]
            dc[i][i + 1] = 1
            dc = tuple(tuple(r) for r in dc)
            assert upper(dc)
            assert elem(f, n, i + 1, i, c) == mm(f, mm(f, elem(f, n, i, i + 1, ci), Ps), dc)
            assert mm(f, mm(f, Ps, elem(f, n, i, i + 1, c)), Ps) == elem(f, n, i + 1, i, c)
    # conjugating elementary matrices by permutation matrices
    for w in X.W:
        for i in range(n):
            for j in range(n):
                if i != j:
                    assert mm(f, mm(f, pmat(w), elem(f, n, i, j, 1)), pmat(pinv(w))) == elem(f, n, w[i], w[j], 1)
done("grp.linear.bn-pair-of-gl (seven groups)")

# ---------------------------------------------------------------- borel-self-normalising
for (q, n), X in GROUPS.items():
    f = X.f
    Bset, Uset = set(X.B), set(X.U)
    NU = [g for g in X.G if conj_into(f, g, X.Ugens, Uset)]
    NB = [g for g in X.G if conj_into(f, g, X.Bgens, Bset)]
    assert set(NU) == Bset and set(NB) == Bset
    # U-invariant subspaces: only the V_k; the standard flag is the only flag fixed by U
    vecs = [v for v in product(range(q), repeat=n) if any(v)]
    inv_sub = set()
    for k in range(1, n):
        for tup in product(vecs, repeat=k):
            s = span(f, tup, n)
            if len(s) == q ** k and all(frozenset(mv(f, u, v) for v in s) == s for u in X.Ugens):
                inv_sub.add(s)
    assert inv_sub == set(X.std)
    fixed_flags = [fl for fl in X.flags if all(all(frozenset(mv(f, u, v) for v in s) == s for s in fl) for u in X.Ugens)]
    assert fixed_flags == [X.std]
    # U is a Sylow p-subgroup, and the number of its conjugates is the number of flags
    p = f.p
    assert len(X.G) % len(X.U) == 0 and (len(X.G) // len(X.U)) % p != 0
    assert len(X.G) // len(NU) == flag_number(q, n) and flag_number(q, n) % p == 1
    if len(X.G) <= 200:
        conj = {frozenset(mm(f, mm(f, g, u), inverse(f, g)) for u in X.U) for g in X.G}
        assert len(conj) == flag_number(q, n)
done("grp.linear.borel-self-normalising (seven groups)")

# ---------------------------------------------------------------- parabolic subgroups
def close_cells(X, start):
    """the cells of the subgroup generated by B and the P_w, w in start:
    a finite set containing I and closed under products is a subgroup."""
    S = set(start) | {tuple(range(X.n))}
    gens = set(start)
    changed = True
    while changed:
        changed = False
        for a in list(gens):
            for c in list(S):
                new = X.met[(a, c)] - S
                if new:
                    S |= new
                    changed = True
    # closed under products of any two of its cells?
    for a in S:
        for c in S:
            assert X.met_any(a, c) <= S
    return frozenset(S)


def subgroup_of_sn(n, gens):
    S = {tuple(range(n))}
    frontier = list(S)
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = pmul_perm(g, x)
            if y not in S:
                S.add(y)
                frontier.append(y)
    return frozenset(S)


for (q, n), X in GROUPS.items():
    f = X.f
    X.met = {}
    for a in X.W:
        Pa = pmat(a)
        for c in X.W:
            Pc = pmat(c)
            X.met[(a, c)] = {X.cell[mm(f, mm(f, Pa, b), Pc)] for b in X.B}
    X.met_any = lambda a, c, X=X: X.met[(a, c)]
    # the subgroups <B, P_w>, then all joins
    over = {close_cells(X, [w]) for w in X.W}
    grew = True
    while grew:
        grew = False
        for a in list(over):
            for c in list(over):
                j = close_cells(X, list(a | c))
                if j not in over:
                    over.add(j)
                    grew = True
    assert len(over) == 2 ** (n - 1)
    # compare with the stabilisers of subflags
    seen = set()
    for mask in range(2 ** (n - 1)):
        J = [i for i in range(n - 1) if mask >> i & 1]
        keep = [k for k in range(n - 1) if k not in J]           # the V_(k+1) that must be fixed
        PJ = [g for g in X.G if all(X.flag[g][k] == X.std[k] for k in keep)]
        cellsJ = frozenset(X.cell[g] for g in PJ)
        assert set(PJ) == {g for g in X.G if X.cell[g] in cellsJ}     # a union of double cosets
        WJ = subgroup_of_sn(n, [simple(n, i) for i in J])
        assert cellsJ == WJ and cellsJ in over
        assert {i for i in range(n - 1) if simple(n, i) in cellsJ} == set(J)
        seen.add(cellsJ)
        # order by blocks
        cuts = [0] + [k + 1 for k in keep] + [n]
        sizes = [cuts[a + 1] - cuts[a] for a in range(len(cuts) - 1)]
        order = 1
        for m in sizes:
            order *= order_gl(q, m)
        order *= q ** sum(sizes[a] * sizes[b] for a in range(len(sizes)) for b in range(a + 1, len(sizes)))
        assert len(PJ) == order == len(X.B) * sum(q ** inv_count(w) for w in WJ)
        # block shape
        blk = [a for a, m in enumerate(sizes) for _ in range(m)]
        assert set(PJ) == {g for g in X.G if all(g[r][c] == 0 for r in range(n) for c in range(n) if blk[r] > blk[c])}
        X.__dict__.setdefault("par", {})[tuple(J)] = PJ
    assert seen == over
# an independent check in GL_3(F_2): every subgroup generated by B and one more element
X = GROUPS[(2, 3)]
f = X.f


def closure(f, gens, n):
    S = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mm(f, g, x)
            if y not in S:
                S.add(y)
                frontier.append(y)
    return frozenset(S)


one_more = {closure(f, X.Bgens + [g], 3) for g in X.G}
assert sorted(len(h) for h in one_more) == [8, 24, 24, 168]
joins = set(one_more)
for a in one_more:
    for c in one_more:
        joins.add(closure(f, list(a | c), 3))
assert sorted(len(h) for h in joins) == [8, 24, 24, 168]
assert sorted(len(v) for v in GROUPS[(2, 3)].par.values()) == [8, 24, 24, 168]
assert sorted(len(v) for v in GROUPS[(3, 3)].par.values()) == [216, 864, 864, 11232]
assert sorted(len(v) for v in GROUPS[(2, 4)].par.values()) == [64, 192, 192, 192, 576, 1344, 1344, 20160]
for q in (2, 3, 4, 5):
    assert sorted(len(v) for v in GROUPS[(q, 2)].par.values()) == [len(GROUPS[(q, 2)].B), len(GROUPS[(q, 2)].G)]
done("grp.linear.parabolic-subgroups (seven groups)")
done("grp.linear.eg-four-subgroups-above-b-in-gl3")
done("x.grp.linear.borel-and-bruhat.13")

# ---------------------------------------------------------------- examples
X = GROUPS[(2, 3)]
assert sorted(len(v) for v in X.cells.values()) == [8, 16, 16, 32, 32, 64] and sum(len(v) for v in X.cells.values()) == 168
assert {w: len(v) for w, v in X.cells.items()} == {(0, 1, 2): 8, (1, 0, 2): 16, (0, 2, 1): 16, (1, 2, 0): 32, (2, 0, 1): 32, (2, 1, 0): 64}
# the conditions on the entries in the table of the example, over F_2 and over F_3
for q3 in (2, 3):
    X3 = GROUPS[(q3, 3)]
    for g in X3.G:
        mu = (g[1][0] * g[2][1] - g[2][0] * g[1][1]) % q3
        if g[2][0]:
            wt = (2, 1, 0) if mu else (2, 0, 1)
        elif g[1][0]:
            wt = (1, 2, 0) if g[2][1] else (1, 0, 2)
        else:
            wt = (0, 2, 1) if g[2][1] else (0, 1, 2)
        assert X3.cell[g] == wt
# the position of the flag (p, L) = g.V relative to (p0, L0), cell by cell
f = X.f
p0, L0 = X.std
desc = {(0, 1, 2): (True, True, True, True), (1, 0, 2): (False, True, True, True), (0, 2, 1): (True, True, True, False),
        (1, 2, 0): (False, True, False, False), (2, 0, 1): (False, False, True, False), (2, 1, 0): (False, False, False, False)}
for w, cellw in X.cells.items():
    fl = {X.flag[g] for g in cellw}
    assert len(fl) == 2 ** inv_count(w) == len(cellw) // 8
    for (pt, ln) in fl:
        assert (pt == p0, pt <= L0, p0 <= ln, ln == L0) == desc[w]
done("grp.linear.eg-six-double-cosets-of-gl3-f2")

f = FLD[5]
g = ((4, 3, 4), (1, 2, 0), (0, 4, 2))
w = (1, 2, 0)                       # w(1) = 2, w(2) = 3, w(3) = 1 in the lesson's numbering
assert rank(f, g, 3) == 3
assert [[corner_rank(f, g, i, j) for j in (1, 2, 3)] for i in range(3)] == [[1, 2, 3], [1, 2, 2], [0, 1, 1]]
assert cell_by_ranks(f, g) == w
step1 = mm(f, elem(f, 3, 0, 1, 1), g)
assert step1 == ((0, 0, 4), (1, 2, 0), (0, 4, 2))
step2 = mm(f, step1, elem(f, 3, 0, 1, 3))
assert step2 == ((0, 0, 4), (1, 0, 0), (0, 4, 2))
step3 = mm(f, step2, elem(f, 3, 1, 2, 2))
assert step3 == ((0, 0, 4), (1, 0, 0), (0, 4, 0)) == mm(f, pmat(w), diag([1, 4, 4]))
bprime = mm(f, diag([1, 4, 4]), mm(f, elem(f, 3, 1, 2, 3), elem(f, 3, 0, 1, 2)))
assert bprime == ((1, 2, 0), (0, 4, 2), (0, 0, 4))
assert mm(f, mm(f, elem(f, 3, 0, 1, 4), pmat(w)), bprime) == g
assert in_Uw(elem(f, 3, 0, 1, 4), w) and inv_count(w) == 2
u, w2, d, c = reduce_bruhat(f, g)
assert (u, w2) == (elem(f, 3, 0, 1, 4), w) and mm(f, d, c) == bprime
done("grp.linear.eg-reduce-a-matrix-over-f5")

# the big cell: all lower left corner minors non-zero
for (q, n), X in GROUPS.items():
    f = X.f
    w0 = tuple(range(n - 1, -1, -1))
    big = {g for g in X.G if all(det(f, tuple(r[:k] for r in g[n - k:])) != 0 for k in range(1, n + 1))}
    assert big == set(X.cells[w0]) and len(big) == q ** X.NN * len(X.B)
    assert inv_count(w0) == X.NN
done("grp.linear.eg-the-big-cell")

for q in (2, 3, 4, 5, 7, 8, 9):
    assert 1 + 2 * q + 2 * q * q + q ** 3 == (1 + q) * (1 + q + q * q) == flag_number(q, 3)
done("grp.linear.eg-flag-count-for-n-three")

# ---------------------------------------------------------------- false statements
X = GROUPS[(2, 2)]
f = X.f
cellw = X.cells[(1, 0)]
assert {mm(f, a, b) for a in cellw for b in cellw} == set(X.G)
assert len(X.cells[(0, 1)]) == 2 and len(cellw) == 4
done("grp.linear.false-double-cosets-multiply")
done("grp.linear.false-double-cosets-equal-size")

for (q, n), X in GROUPS.items():
    f = X.f
    low = [tuple(zip(*b)) for b in X.B]
    LU = {mm(f, l, b) for l in low for b in X.B}
    minors = {g for g in X.G if all(det(f, tuple(r[:k] for r in g[:k])) != 0 for k in range(1, n + 1))}
    assert LU == minors and len(LU) == (q - 1) ** n * q ** (n * (n - 1))
    assert pmat(simple(n, 0)) not in LU
    # LU = w0 (big cell)
    w0 = pmat(tuple(range(n - 1, -1, -1)))
    assert LU == {mm(f, w0, g) for g in X.cells[tuple(range(n - 1, -1, -1))]}
done("grp.linear.false-lu-decomposition, x.grp.linear.borel-and-bruhat.16")

X = GROUPS[(2, 3)]
f = X.f
point_stab = [g for g in X.G if g[1][0] == 0 and g[2][0] == 0]
assert len(X.B) == 8 and len(point_stab) == 24 and set(X.B) < set(point_stab)
assert set(point_stab) == set(X.par[(1,)])        # J = {2} in the lesson's numbering
done("grp.linear.false-borel-is-maximal")

X = GROUPS[(3, 2)]
f = X.f
w = pmat((1, 0))
t = diag([1, 2])
assert mm(f, t, w) == mm(f, w, diag([2, 1])) and t != ident(2)
done("grp.linear.false-bruhat-factors-are-unique")

# ---------------------------------------------------------------- exercises
# Exercise 1
X = GROUPS[(5, 2)]
f = X.f
w = pmat((1, 0))
g1, g2, g3 = ((2, 3), (1, 3)), ((3, 1), (0, 2)), ((0, 2), (3, 1))
assert X.cell[g1] == (1, 0) and X.cell[g2] == (0, 1) and X.cell[g3] == (1, 0)
assert mm(f, mm(f, ((1, 2), (0, 1)), w), ((1, 3), (0, 2))) == g1
assert mm(f, w, ((3, 1), (0, 2))) == g3
assert sum(1 for b in X.B for c in X.B if mm(f, mm(f, b, w), c) == g1) == 16
done("x.grp.linear.borel-and-bruhat.01")

# Exercise 2
f = FLD[2]
h1 = ((1, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 0), (0, 1, 0, 1))
assert rank(f, h1, 4) == 4
r1 = [[corner_rank(f, h1, i, j) for j in (1, 2, 3, 4)] for i in range(4)]
EX2A = (r1, cell_by_ranks(f, h1))
f = FLD[3]
h2 = ((0, 1, 2), (1, 1, 0), (2, 2, 1))
assert rank(f, h2, 3) == 3
r2 = [[corner_rank(f, h2, i, j) for j in (1, 2, 3)] for i in range(3)]
EX2B = (r2, cell_by_ranks(f, h2))
assert EX2A == ([[1, 2, 3, 4], [1, 2, 3, 3], [1, 2, 2, 2], [0, 1, 1, 1]], (2, 3, 1, 0))
assert EX2B == ([[1, 2, 3], [1, 1, 2], [1, 1, 1]], (2, 0, 1))
assert GROUPS[(2, 4)].cell[h1] == (2, 3, 1, 0) and inv_count((2, 3, 1, 0)) == 5
assert reduce_bruhat(FLD[3], h2)[1] == (2, 0, 1)
f = FLD[3]
u2, w2, d2, c2 = reduce_bruhat(f, h2)
assert u2 == elem(f, 3, 1, 2, 2) and in_Uw(u2, w2)
assert mm(f, d2, c2) == ((2, 2, 1), (0, 1, 2), (0, 0, 1))
m1 = mm(f, elem(f, 3, 1, 2, 1), h2)
m2 = mm(f, mm(f, m1, elem(f, 3, 0, 1, 2)), elem(f, 3, 0, 2, 1))
assert m2 == ((0, 1, 2), (0, 0, 1), (2, 0, 0))
m3 = mm(f, m2, elem(f, 3, 1, 2, 1))
assert m3 == ((0, 1, 0), (0, 0, 1), (2, 0, 0)) == mm(f, pmat((2, 0, 1)), diag([2, 1, 1]))
assert mm(f, diag([2, 1, 1]), mm(f, elem(f, 3, 1, 2, 2), mm(f, elem(f, 3, 0, 2, 2), elem(f, 3, 0, 1, 1)))) == ((2, 2, 1), (0, 1, 2), (0, 0, 1))
assert mm(f, mm(f, elem(f, 3, 1, 2, 2), pmat((2, 0, 1))), ((2, 2, 1), (0, 1, 2), (0, 0, 1))) == h2
done("x.grp.linear.borel-and-bruhat.02")

# Exercise 3
X = GROUPS[(3, 2)]
assert len(X.cells[(1, 0)]) == 36 and len(X.G) == 48 and 48 % 36 != 0
X = GROUPS[(2, 3)]
f = X.f
c3 = (1, 2, 0)
assert pinv(c3) == (2, 0, 1) != c3
assert {inverse(f, g) for g in X.cells[c3]} == set(X.cells[pinv(c3)])
for (q, n), X in GROUPS.items():
    for w in X.W:
        assert {inverse(X.f, g) for g in X.cells[w]} == set(X.cells[pinv(w)])
done("x.grp.linear.borel-and-bruhat.03, x.grp.linear.borel-and-bruhat.06")

# Exercise 4
X = GROUPS[(2, 4)]
lens = [0] * 7
for w in X.W:
    lens[inv_count(w)] += 1
assert lens == [1, 3, 5, 6, 5, 3, 1]
assert sorted(set(len(v) for v in X.cells.values())) == [64, 128, 256, 512, 1024, 2048, 4096]
assert sum(lens[l] * 64 * 2 ** l for l in range(7)) == 20160 == 64 * 315
assert 4096 * 315 == 64 * 20160          # the big cell is 64/315 of the group
for q in (2, 3, 4, 5):
    X = GROUPS[(q, 2)]
    assert len(X.cells[(1, 0)]) * (q + 1) == q * len(X.G)
done("x.grp.linear.borel-and-bruhat.04")

# Exercise 5
EX5 = {}
for q in (2, 3):
    X = GROUPS[(q, 3)]
    f = X.f
    Bset = set(X.B)
    for w in X.W:
        P, Pi = pmat(w), pmat(pinv(w))
        inter = [b for b in X.B if mm(f, mm(f, Pi, b), P) in Bset]
        zeros = sorted((k + 1, l + 1) for k in range(3) for l in range(k + 1, 3) if all(b[k][l] == 0 for b in inter))
        EX5.setdefault(w, set()).add((tuple(zeros), len(inter) == (q - 1) ** 3 * q ** (3 - len(zeros))))
expected5 = {(0, 1, 2): (), (1, 0, 2): ((1, 2),), (0, 2, 1): ((2, 3),), (1, 2, 0): ((1, 2), (1, 3)),
             (2, 0, 1): ((1, 3), (2, 3)), (2, 1, 0): ((1, 2), (1, 3), (2, 3))}
for w, val in EX5.items():
    assert val == {(expected5[w], True)}
done("x.grp.linear.borel-and-bruhat.05")

# Exercise 6: U P_w B = B P_w B; a double coset is a subgroup only for w = 1
for (q, n), X in GROUPS.items():
    f = X.f
    if len(X.G) > 1000:
        continue
    for w in X.W:
        P = pmat(w)
        assert {mm(f, mm(f, u, P), b) for u in X.U for b in X.B} == set(X.cells[w])
        is_subgroup = ident(n) in X.cells[w]
        assert is_subgroup == (w == tuple(range(n)))
done("x.grp.linear.borel-and-bruhat.06 (parts a and c)")

# Exercise 9 is the polynomial identity above; here the insertion step: putting n into
# position k (counted from the right, k = 0..n-1) adds exactly k inversions
for n in range(2, 6):
    for w in permutations(range(n - 1)):
        for k in range(n):
            new = list(w)
            new.insert(n - 1 - k, n - 1)
            assert inv_count(new) == inv_count(w) + k
done("x.grp.linear.borel-and-bruhat.09")

# Exercise 10: orbits on pairs of cosets and double cosets, in GL_3(F_2) with H = B
X = GROUPS[(2, 3)]
f = X.f
pairs = {}
for a in X.G[::7]:
    for c in X.G[::5]:
        key = X.cell[mm(f, inverse(f, a), c)]
        pairs.setdefault(key, set()).add((X.flag[a], X.flag[c]))
assert len(pairs) == 6
allp = [p for v in pairs.values() for p in v]
assert len(allp) == len(set(allp))       # the double coset depends only on the pair of cosets
done("x.grp.linear.borel-and-bruhat.10")

# Exercise 11
for q in (2, 3, 4, 5):
    X = GROUPS[(q, 2)]
    f = X.f
    Bset = set(X.B)
    big = X.cells[(1, 0)]
    cnt = sum(1 for x in big for y in big if mm(f, x, y) in Bset)
    assert cnt == q * len(X.B) ** 2 and cnt * q == len(big) ** 2
    assert {mm(f, x, y) for x in (big if len(big) <= 150 else big[::7]) for y in big} == set(X.G)
done("x.grp.linear.borel-and-bruhat.11")

# Exercise 14 and 15
for (q, n), X in GROUPS.items():
    f = X.f
    # U is the only subgroup of B of its order: the elements of B of p-power order are U
    p = f.p

    def order(g):
        k, x = 1, g
        while x != ident(n):
            x = mm(f, x, g)
            k += 1
        return k

    if len(X.B) <= 300:
        ppow = {b for b in X.B if (lambda o: p ** 20 % o == 0)(order(b))}
        assert ppow == set(X.U)
assert flag_number(3, 3) == 52 and flag_number(2, 4) == 315 and flag_number(5, 2) == 6 and flag_number(4, 2) == 5
assert 52 % 3 == 1 and 315 % 2 == 1 and 6 % 5 == 1 and 5 % 2 == 1
for q in (2, 3):
    X = GROUPS[(q, 3)]
    f = X.f
    t = elem(f, 3, 0, 2, 1)
    fixed = [fl for fl in X.flags if all(frozenset(mv(f, t, v) for v in s) == s for s in fl)]
    assert len(fixed) == 2 * q + 1
    # the Sylow p-subgroups containing t: conjugates g U g^-1, one for each flag g V
    reps = {}
    for g in X.G:
        reps.setdefault(X.flag[g], g)
    assert len(reps) == flag_number(q, 3)
    Uset = set(X.U)
    containing = [fl for fl, g in reps.items() if mm(f, mm(f, inverse(f, g), t), g) in Uset]
    assert len(containing) == 2 * q + 1 and set(containing) == set(fixed)
X = GROUPS[(2, 3)]
f = X.f
invols = [g for g in X.G if g != ident(3) and mm(f, g, g) == ident(3)]
assert len(invols) == 21 and sum(1 for u in X.U if u != ident(3) and mm(f, u, u) == ident(3)) == 5
done("x.grp.linear.borel-and-bruhat.14")
done("x.grp.linear.borel-and-bruhat.15")

# Exercise 17: the orbit of U on the flag P_w V has q^l(w) elements, and these orbits are the B-orbits
for (q, n) in [(2, 2), (3, 2), (5, 2), (2, 3), (3, 3), (2, 4)]:
    X = GROUPS[(q, n)]
    f = X.f
    tot = 0
    for w in X.W:
        P = pmat(w)
        orbU = {X.flag[mm(f, u, P)] for u in X.U}
        orbB = {X.flag[g] for g in X.cells[w]}
        assert orbU == orbB and len(orbU) == q ** inv_count(w)
        tot += len(orbU)
    assert tot == flag_number(q, n) and tot % f.p == 1
done("x.grp.linear.borel-and-bruhat.17")

# Exercise 18: the groups above B in GL_3(F_3) of order 864 are solvable; a group is
# solvable iff its derived series reaches 1. Tested on the block group with blocks 2 + 1.
X = GROUPS[(3, 3)]
f = X.f


def derived(f, H, n):
    H = list(H)
    comms = set()
    for a in H:
        ai = inverse(f, a)
        for b in H:
            comms.add(mm(f, mm(f, a, b), mm(f, ai, inverse(f, b))))
    return closure(f, list(comms), n)


X2 = GROUPS[(3, 2)]
series = [frozenset(X2.G)]
while len(series[-1]) > 1 and len(series) < 8:
    series.append(derived(X2.f, series[-1], 2))
assert [len(s) for s in series] == [48, 24, 8, 2, 1]          # GL_2(F_3) is solvable
X4 = GROUPS[(4, 2)]
f4 = X4.f
SL = [g for g in X4.G if det(f4, g) == 1]
assert len(SL) == 60 and len(derived(f4, SL, 2)) == 60        # SL_2(F_4) is perfect
done("x.grp.linear.borel-and-bruhat.18")

# Exercise 19: B union B P_w B is a subgroup exactly for w = 1 and the adjacent transpositions
for (q, n), X in GROUPS.items():
    e = tuple(range(n))
    for w in X.W:
        S = {e, w}
        closed = all(X.met[(a, c)] <= S for a in S for c in S)
        assert closed == (w == e or w in [simple(n, i) for i in range(n - 1)])
done("x.grp.linear.borel-and-bruhat.19")

# Exercise 20: SL_2(F_q) and PGL_2(F_q)
for q in (2, 3, 4, 5):
    X = GROUPS[(q, 2)]
    f = X.f
    SL = [g for g in X.G if det(f, g) == 1]
    BS = [g for g in SL if upper(g)]
    assert len(BS) == q * (q - 1) and len(SL) == q * (q * q - 1) and len(SL) // len(BS) == q + 1
    wS = ((0, f.neg[1]), (1, 0))
    assert det(f, wS) == 1
    cellS = {mm(f, mm(f, b, wS), c) for b in BS for c in BS}
    assert cellS == {g for g in SL if g[1][0] != 0} and len(cellS) == q * len(BS)
    assert len(cellS) + len(BS) == len(SL)
    US = [g for g in BS if unitri(g)]
    assert len({mm(f, mm(f, u, wS), b) for u in US for b in BS}) == len(cellS)
    # PGL_2: classes modulo scalars
    scal = [diag([c, c]) for c in range(1, q)]
    cls = lambda g: frozenset(mm(f, z, g) for z in scal)
    PG = {cls(g) for g in X.G}
    PB = {cls(g) for g in X.B}
    Pcell = {cls(g) for g in X.cells[(1, 0)]}
    assert len(PG) == q * (q * q - 1) and len(PB) == q * (q - 1) and len(Pcell) == q * q * (q - 1)
    assert PB | Pcell == PG and not (PB & Pcell) and len(PG) // len(PB) == q + 1
done("x.grp.linear.borel-and-bruhat.20")

# Exercise 21: the groups P_J are self-normalising and no two are conjugate
for (q, n) in [(2, 2), (3, 2), (5, 2), (2, 3), (3, 3), (2, 4)]:
    X = GROUPS[(q, n)]
    f = X.f
    pars = {J: set(P) for J, P in X.par.items()}
    for J, P in pars.items():
        # generators of P_J: those of B and the P_s, s in J
        gens = X.Bgens + [pmat(simple(n, i)) for i in J]
        for K, Q in pars.items():
            if len(Q) != len(P):
                continue
            # g = b P_w b' conjugates P_J onto P_K iff P_w does (b lies in P_K and b' in P_J),
            # so in the two large groups only the permutation matrices are tried
            cands = X.G if len(X.G) < 1000 else [pmat(w) for w in X.W]
            conj = [g for g in cands if conj_into(f, g, gens, Q)]
            if K == J:
                assert set(conj) == P & set(cands)
            else:
                assert conj == []
done("x.grp.linear.borel-and-bruhat.21")

print("all checks passed")
