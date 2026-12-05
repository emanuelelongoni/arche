"""Checks of the concrete claims in 04-transvections.md.

Run from the cluster directory: python3 checks/transvections.py
Needs sympy. Fields are built with exact arithmetic as in the cluster's conventions:
F_p as integers mod p, F_4 = F_2[w]/(w^2 + w + 1), F_8 = F_2[t]/(t^3 + t + 1),
F_9 = F_3[i]/(i^2 + 1). An element of F_{p^k} is stored as the integer whose base-p
digits (lowest first) are its coefficients, so 0 and 1 are the field's 0 and 1 and the
prime field is {0, ..., p - 1}. Matrices are tuples of rows; indices in E_ij are from 1.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd

from sympy import Matrix, Rational, cos, eye, pi, simplify, sin, symbols, zeros


# --- finite fields ------------------------------------------------------------------
class Field:
    def __init__(self, p, k=1, modulus=None):
        """modulus: the coefficients m_0, ..., m_{k-1} of the monic polynomial x^k + ... + m_0."""
        self.p, self.k, self.q = p, k, p ** k
        q = self.q

        def digits(a):
            return [(a // p ** i) % p for i in range(k)]

        def number(ds):
            return sum(d * p ** i for i, d in enumerate(ds))

        def pmul(a, b):
            c = [0] * (2 * k - 1)
            for i, x in enumerate(digits(a)):
                for j, y in enumerate(digits(b)):
                    c[i + j] += x * y
            for d in range(2 * k - 2, k - 1, -1):
                t, c[d] = c[d], 0
                for i, m in enumerate(modulus or [0]):
                    c[d - k + i] -= t * m
            return number([x % p for x in c[:k]])

        self.add = [[number([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        for a, b, c in product(range(q), repeat=3):
            assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
            assert self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def div(self, a, b):
        return self.mul[a][self.inv[b]]

    def from_int(self, n):
        """The image of the integer n in the field (an element of the prime field)."""
        return n % self.p

    def squares(self):
        return {self.mul[a][a] for a in range(1, self.q)}


F = {2: Field(2), 3: Field(3), 5: Field(5), 7: Field(7),
     4: Field(2, 2, [1, 1]), 8: Field(2, 3, [1, 1, 0]), 9: Field(3, 2, [1, 0])}


def done(unit):
    print("ok", unit)


# --- matrices over a finite field ---------------------------------------------------
def mmul(a, b, f):
    n = len(a)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            s = 0
            for t in range(n):
                s = f.add[s][f.mul[a[i][t]][b[t][j]]]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def prod_f(ms, f, n):
    out = ident(n)
    for m in ms:
        out = mmul(out, m, f)
    return out


def det(a, f):
    n = len(a)
    if n == 1:
        return a[0][0]
    s = 0
    for j in range(n):
        minor = tuple(tuple(a[i][k] for k in range(n) if k != j) for i in range(1, n))
        term = f.mul[a[0][j]][det(minor, f)]
        s = f.add[s][term if j % 2 == 0 else f.neg[term]]
    return s


def ident(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def elem(n, i, j, c):
    """E_ij(c) = I + c e_ij, indices from 1."""
    return tuple(tuple(1 if r == s else (c if (r, s) == (i - 1, j - 1) else 0) for s in range(n)) for r in range(n))


def diag(ds):
    n = len(ds)
    return tuple(tuple(ds[i] if i == j else 0 for j in range(n)) for i in range(n))


def msub(a, b, f):
    return tuple(tuple(f.sub(x, y) for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def mneg(a, f):
    return tuple(tuple(f.neg[x] for x in r) for r in a)


def is_zero(a):
    return all(x == 0 for r in a for x in r)


def rank(a, f):
    rows = [list(r) for r in a]
    n, m = len(rows), len(rows[0])
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = f.inv[rows[r][c]]
        rows[r] = [f.mul[inv][x] for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                k = rows[i][c]
                rows[i] = [f.sub(x, f.mul[k][y]) for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def all_matrices(n, f):
    for entries in product(range(f.q), repeat=n * n):
        yield tuple(tuple(entries[i * n:(i + 1) * n]) for i in range(n))


def gl(n, f):
    return [m for m in all_matrices(n, f) if det(m, f) != 0]


def sl(n, f):
    return [m for m in all_matrices(n, f) if det(m, f) == 1]


def inverse(a, f):
    n = len(a)
    rows = [list(a[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if rows[i][c] != 0)
        rows[c], rows[piv] = rows[piv], rows[c]
        inv = f.inv[rows[c][c]]
        rows[c] = [f.mul[inv][x] for x in rows[c]]
        for i in range(n):
            if i != c and rows[i][c] != 0:
                k = rows[i][c]
                rows[i] = [f.sub(x, f.mul[k][y]) for x, y in zip(rows[i], rows[c])]
    return tuple(tuple(r[n:]) for r in rows)


def order(g, f):
    n = len(g)
    k, h = 1, g
    while h != ident(n):
        h = mmul(h, g, f)
        k += 1
    return k


def closure(gens, f, n):
    """The subgroup generated by gens (a finite group, so products suffice)."""
    e = ident(n)
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = mmul(g, s, f)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        frontier = new
    return seen


def comm(x, y, f):
    return mmul(mmul(x, y, f), mmul(inverse(x, f), inverse(y, f), f), f)


def derived(group, f):
    n = len(next(iter(group)))
    cs = {comm(x, y, f) for x in group for y in group}
    return closure(list(cs), f, n)


def conj_class(x, group, f):
    return {mmul(mmul(g, x, f), inverse(g, f), f) for g in group}


def conj_orbit(x, gens, f):
    """The class of x under the group generated by gens, by closing under conjugation."""
    invs = [inverse(g, f) for g in gens]
    seen, frontier = {x}, [x]
    while frontier:
        new = []
        for y in frontier:
            for g, gi in zip(gens, invs):
                z = mmul(mmul(g, y, f), gi, f)
                if z not in seen:
                    seen.add(z)
                    new.append(z)
        frontier = new
    return seen


def is_transvection(g, f):
    n = len(g)
    N = msub(g, ident(n), f)
    return (not is_zero(N)) and rank(N, f) == 1 and is_zero(mmul(N, N, f))


def elementaries(n, f):
    return [elem(n, i, j, c) for i in range(1, n + 1) for j in range(1, n + 1) if i != j for c in range(1, f.q)]


# --- integer matrices ---------------------------------------------------------------
def imul(a, b):
    return ((a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]))


def iprod(*ms):
    out = ((1, 0), (0, 1))
    for m in ms:
        out = imul(out, m)
    return out


def E12(c):
    return ((1, c), (0, 1))


def E21(c):
    return ((1, 0), (c, 1))


def idet(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


I2 = ((1, 0), (0, 1))


# ====================================================================================
# grp.linear.pair-diagonal-over-f5-and-euclid-over-z
f5 = F[5]
A = diag((2, 3))
assert det(A, f5) == 1
s1 = mmul(elem(2, 2, 1, 1), A, f5)
assert s1 == ((2, 0), (2, 3))
s2 = mmul(elem(2, 1, 2, 2), s1, f5)
assert s2 == ((1, 1), (2, 3))
s3 = mmul(elem(2, 2, 1, 3), s2, f5)
assert s3 == ((1, 1), (0, 1)) == elem(2, 1, 2, 1)
assert prod_f([elem(2, 2, 1, 4), elem(2, 1, 2, 3), elem(2, 2, 1, 2), elem(2, 1, 2, 1)], f5, 2) == A
B = ((8, 3), (5, 2))
assert idet(B) == 1
b1 = imul(E12(-1), B)
assert b1 == ((3, 1), (5, 2))
b2 = imul(E21(-1), b1)
assert b2 == ((3, 1), (2, 1))
b3 = imul(E12(-1), b2)
assert b3 == ((1, 0), (2, 1))
b4 = imul(E21(-2), b3)
assert b4 == I2
assert iprod(E12(1), E21(1), E12(1), E21(2)) == B
assert iprod(E12(1), E21(1), E12(1), E21(1), E21(1)) == B
assert [divmod(8, 5), divmod(5, 3), divmod(3, 2), divmod(2, 1)] == [(1, 3), (1, 2), (1, 1), (2, 0)]
# a matrix of determinant 2 over F_5 reduces to diag(1, 2), never to I: determinant is kept
assert all(det(e, f5) == 1 for e in elementaries(2, f5))
done("grp.linear.pair-diagonal-over-f5-and-euclid-over-z")

# ====================================================================================
# instances of grp.linear.transvection-properties (does not earn the mark script)
for q in (2, 3, 4):
    f = F[q]
    for n in (2, 3):
        vecs = [v for v in product(range(q), repeat=n) if any(v)]
        pairs = []
        for u in vecs:
            for fo in vecs:
                s = 0
                for x_, y_ in zip(u, fo):
                    s = f.add[s][f.mul[x_][y_]]
                if s == 0:
                    pairs.append((u, fo))
        tv = {}
        for u, fo in pairs:
            t = tuple(tuple(f.add[1 if r == c else 0][f.mul[u[r]][fo[c]]] for c in range(n)) for r in range(n))
            tv.setdefault(t, []).append((u, fo))
        # part 2: each transvection comes from exactly q - 1 pairs, all of the form (cu, c^-1 f)
        assert all(len(v) == q - 1 for v in tv.values())
        for t, ps in tv.items():
            u0, f0 = ps[0]
            for u1, f1 in ps:
                c = next(c for c in range(1, q) if tuple(f.mul[c][x_] for x_ in u0) == u1)
                assert tuple(f.mul[f.inv[c]][x_] for x_ in f0) == f1
        # part 1, (a) <=> (c): brute force over GL_n
        brute = {g for g in gl(n, f) if is_transvection(g, f)}
        assert brute == set(tv)
        allv = list(product(range(q), repeat=n))
        for t in tv:
            # part 3 and part 4
            assert det(t, f) == 1 and order(t, f) == f.p
            # part 1 (b): the fixed vectors form a hyperplane H and every tv - v lies in H
            def apply(m, v):
                out = []
                for r in range(n):
                    s = 0
                    for c in range(n):
                        s = f.add[s][f.mul[m[r][c]][v[c]]]
                    out.append(s)
                return tuple(out)
            H = {v for v in allv if apply(t, v) == v}
            assert len(H) == q ** (n - 1)
            assert all(tuple(f.sub(x_, y_) for x_, y_ in zip(apply(t, v), v)) in H for v in allv)
print("instances checked: grp.linear.transvection-properties (n = 2, 3; q = 2, 3, 4)")

# ====================================================================================
# instances of grp.linear.elementary-matrix-relations, symbolically
a, b = symbols("a b")


def E_sym(n, i, j, c):
    m = eye(n)
    m[i - 1, j - 1] = c
    return m


for n in (3, 4):
    idx = range(1, n + 1)
    for i, j in product(idx, idx):
        if i == j:
            continue
        assert E_sym(n, i, j, a) * E_sym(n, i, j, b) == E_sym(n, i, j, a + b)
        for k in idx:
            if k not in (i, j):
                x, y = E_sym(n, i, j, a), E_sym(n, j, k, b)
                assert (x * y * x.inv() * y.inv()).expand() == E_sym(n, i, k, a * b)
        for k, l in product(idx, idx):
            if k != l and j != k and i != l:
                assert E_sym(n, i, j, a) * E_sym(n, k, l, b) == E_sym(n, k, l, b) * E_sym(n, i, j, a)
    ds = symbols("d1:%d" % (n + 1), nonzero=True)
    D = Matrix.diag(*ds)
    for i, j in product(idx, idx):
        if i != j:
            assert simplify(D * E_sym(n, i, j, a) * D.inv() - E_sym(n, i, j, ds[i - 1] / ds[j - 1] * a)) == zeros(n)
print("instances checked: grp.linear.elementary-matrix-relations (n = 3, 4, symbolic)")

# ====================================================================================
# instances of grp.linear.conjugacy-of-transvections
for q in (3, 5, 7, 9):
    f = F[q]
    G = sl(2, f)
    sq = f.squares()
    for c in range(1, q):
        cls = conj_class(elem(2, 1, 2, c), G, f)
        for c2 in range(1, q):
            assert (elem(2, 1, 2, c2) in cls) == (f.div(c2, c) in sq)
# part 1: g t_{u,f} g^-1 = t_{gu, f g^-1}, for every g in GL_2(F_3) and every (u, f)
f3 = F[3]
for g in gl(2, f3):
    gi = inverse(g, f3)
    for u in [(1, 0), (0, 1), (1, 1), (1, 2)]:
        fo = (f3.neg[u[1]], u[0])  # a form vanishing at u
        t = ((f3.add[1][f3.mul[u[0]][fo[0]]], f3.mul[u[0]][fo[1]]), (f3.mul[u[1]][fo[0]], f3.add[1][f3.mul[u[1]][fo[1]]]))
        gu = (f3.add[f3.mul[g[0][0]][u[0]]][f3.mul[g[0][1]][u[1]]], f3.add[f3.mul[g[1][0]][u[0]]][f3.mul[g[1][1]][u[1]]])
        fg = (f3.add[f3.mul[fo[0]][gi[0][0]]][f3.mul[fo[1]][gi[1][0]]], f3.add[f3.mul[fo[0]][gi[0][1]]][f3.mul[fo[1]][gi[1][1]]])
        t2 = ((f3.add[1][f3.mul[gu[0]][fg[0]]], f3.mul[gu[0]][fg[1]]), (f3.mul[gu[1]][fg[0]], f3.add[1][f3.mul[gu[1]][fg[1]]]))
        assert mmul(mmul(g, t, f3), gi, f3) == t2
print("instances checked: grp.linear.conjugacy-of-transvections (q = 3, 5, 7, 9; part 1 over F_3)")

# ====================================================================================
# instances of grp.linear.transvections-generate


def reduce_proof_a(Amat, f):
    """Run Proof A; return (P, Q) with P A Q = diag(1, ..., 1, det A), as lists of factors."""
    n = len(Amat)
    if n == 1:
        return [], []
    M = [list(r) for r in Amat]
    left, right = [], []

    def lmul(e):
        nonlocal M
        M = [list(r) for r in mmul(e, tuple(tuple(r) for r in M), f)]
        left.append(e)

    def rmul(e):
        nonlocal M
        M = [list(r) for r in mmul(tuple(tuple(r) for r in M), e, f)]
        right.append(e)

    if all(M[k][0] == 0 for k in range(1, n)):
        lmul(elem(n, 2, 1, 1))
    k = next(k for k in range(1, n) if M[k][0] != 0)
    if M[0][0] != 1:
        lmul(elem(n, 1, k + 1, f.div(f.sub(1, M[0][0]), M[k][0])))
    assert M[0][0] == 1
    for k in range(1, n):
        if M[k][0] != 0:
            lmul(elem(n, k + 1, 1, f.neg[M[k][0]]))
    for l in range(1, n):
        if M[0][l] != 0:
            rmul(elem(n, 1, l + 1, f.neg[M[0][l]]))
    A1 = tuple(tuple(M[i][j] for j in range(1, n)) for i in range(1, n))
    P1, Q1 = reduce_proof_a(A1, f)

    def embed(e):
        return tuple(tuple(1 if (r, s) == (0, 0) else (0 if r == 0 or s == 0 else e[r - 1][s - 1]) for s in range(n)) for r in range(n))

    # P = P1~ * (left factors in reverse order of application), Q = right factors * Q1~
    P = [embed(e) for e in P1] + list(reversed(left))
    Q = right + [embed(e) for e in Q1]
    return P, Q


def is_elementary(e, f):
    n = len(e)
    off = [(r, s) for r in range(n) for s in range(n) if r != s and e[r][s] != 0]
    return all(e[r][r] == 1 for r in range(n)) and len(off) <= 1


for n, q in ((2, 5), (3, 2), (2, 3)):
    f = F[q]
    for Am in gl(n, f):
        P, Q = reduce_proof_a(Am, f)
        assert all(is_elementary(e, f) for e in P + Q)
        assert mmul(mmul(prod_f(P, f, n), Am, f), prod_f(Q, f, n), f) == diag([1] * (n - 1) + [det(Am, f)])
for n, q in ((2, 2), (2, 3), (2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (3, 2), (3, 3)):
    f = F[q]
    H = closure(elementaries(n, f), f, n)
    size = len(sl(n, f)) if (n, q) != (3, 3) else 5616
    assert len(H) == size and all(det(h, f) == 1 for h in H)
print("instances checked: grp.linear.transvections-generate (SL_2(F_q), q <= 9; SL_3(F_2), SL_3(F_3); Proof A on GL_2(F_3), GL_2(F_5), GL_3(F_2))")

# ====================================================================================
# instances of grp.linear.transvections-conjugate
for q in (2, 3, 4, 5, 7, 8, 9):
    f = F[q]
    G = sl(2, f)
    T = {g for g in G if is_transvection(g, f)}
    assert len(T) == q * q - 1
    classes = []
    rest = set(T)
    while rest:
        x = rest.pop()
        c = conj_class(x, G, f)
        assert c <= T
        rest -= c
        classes.append(c)
    if q % 2 == 0:
        assert [len(c) for c in classes] == [q * q - 1]
    else:
        assert sorted(len(c) for c in classes) == [(q * q - 1) // 2] * 2
for q in (2, 3):
    f = F[q]
    gens = elementaries(3, f)
    orbit = conj_orbit(elem(3, 1, 2, 1), gens, f)
    assert len(orbit) == (q ** 3 - 1) * (q ** 2 - 1) // (q - 1)
    assert all(is_transvection(t, f) for t in orbit)
print("instances checked: grp.linear.transvections-conjugate (SL_2(F_q), q <= 9; SL_3(F_2), SL_3(F_3))")

# ====================================================================================
# instances of grp.linear.sl-perfect
for q in (2, 3, 4, 5, 7):
    f = F[q]
    G = sl(2, f)
    D = derived(G, f)
    expected = {2: 3, 3: 8}.get(q, len(G))
    assert len(D) == expected
f2 = F[2]
G = sl(3, f2)
assert len(derived(G, f2)) == 168
for q in (2, 3, 4, 5):
    f = F[q]
    G = gl(2, f)
    D = derived(G, f)
    assert len(D) == (3 if q == 2 else len(sl(2, f)))
    assert all(det(d, f) == 1 for d in D)
print("instances checked: grp.linear.sl-perfect (SL_2(F_q), q <= 7; SL_3(F_2); GL_2(F_q), q <= 5)")

# ====================================================================================
# instances of grp.linear.sl2-over-the-integers


def euclid_reduce(Am):
    """Part 1 of the proof: return the list of left factors (as integer matrices) used."""
    M, used = Am, []

    def left(e):
        nonlocal M
        M = imul(e, M)
        used.append(e)

    while M[0][0] != 0 and M[1][0] != 0:
        a_, c_ = M[0][0], M[1][0]
        if abs(a_) >= abs(c_):
            s = (a_ - a_ % abs(c_)) // c_
            left(E12(-s))
            assert 0 <= M[0][0] < abs(c_)
        else:
            s = (c_ - c_ % abs(a_)) // a_
            left(E21(-s))
            assert 0 <= M[1][0] < abs(a_)
    if M[0][0] == 0:
        eps = M[1][0]
        assert eps in (1, -1)
        left(E12(eps))
        left(E21(-eps))
    else:
        eps = M[0][0]
        assert eps in (1, -1)
        left(((eps, 0), (0, eps)))
    assert M[0][0] == 1 and M[1][0] == 0 and M[1][1] == 1
    return used, M


w = iprod(E12(1), E21(-1), E12(1))
assert w == ((0, 1), (-1, 0)) and imul(w, w) == ((-1, 0), (0, -1))
count = 0
for a_, b_, c_, d_ in product(range(-12, 13), repeat=4):
    if a_ * d_ - b_ * c_ == 1:
        euclid_reduce(((a_, b_), (c_, d_)))
        count += 1
assert count > 1000


def sl2_mod(m):
    return {((a_, b_), (c_, d_)) for a_, b_, c_, d_ in product(range(m), repeat=4) if (a_ * d_ - b_ * c_) % m == 1}


def closure_mod(gens, m):
    e = ((1, 0), (0, 1))
    seen, frontier = {e}, [e]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = imul(g, s)
                h = tuple(tuple(x % m for x in r) for r in h)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        frontier = new
    return seen


for m in range(2, 13):
    assert closure_mod([E12(1), E21(1)], m) == sl2_mod(m)
print("instances checked: grp.linear.sl2-over-the-integers (entries up to 12; m = 2, ..., 12)")

# ====================================================================================
# grp.linear.eg-quarter-turn-as-three-transvections
assert iprod(E12(1), E21(-1)) == ((0, 1), (-1, 1))
assert w == ((0, 1), (-1, 0))
assert imul(w, w) == ((-1, 0), (0, -1))
x = symbols("x", nonzero=True)
Ws = Matrix([[1, x], [0, 1]]) * Matrix([[1, 0], [-1 / x, 1]]) * Matrix([[1, x], [0, 1]])
assert simplify(Ws - Matrix([[0, x], [-1 / x, 0]])) == zeros(2)
assert prod_f([elem(2, 1, 2, 1), elem(2, 2, 1, 1), elem(2, 1, 2, 1)], F[2], 2) == ((0, 1), (1, 0))
th = -pi / 2
assert Matrix([[cos(th), -sin(th)], [sin(th), cos(th)]]) == Matrix([[0, 1], [-1, 0]])
done("grp.linear.eg-quarter-turn-as-three-transvections")

# ====================================================================================
# grp.linear.eg-diagonal-matrix-as-transvections
Ds = Matrix([[x, 0], [0, 1 / x]])
st1 = Matrix([[1, 0], [1, 1]]) * Ds
assert simplify(st1 - Matrix([[x, 0], [x, 1 / x]])) == zeros(2)
st2 = Matrix([[1, (1 - x) / x], [0, 1]]) * st1
assert simplify(st2 - Matrix([[1, (1 - x) / x ** 2], [x, 1 / x]])) == zeros(2)
st3 = Matrix([[1, 0], [-x, 1]]) * st2
assert simplify(st3 - Matrix([[1, (1 - x) / x ** 2], [0, 1]])) == zeros(2)
rhs = Matrix([[1, 0], [-1, 1]]) * Matrix([[1, 1 - 1 / x], [0, 1]]) * Matrix([[1, 0], [x, 1]]) * Matrix([[1, 1 / x ** 2 - 1 / x], [0, 1]])
assert simplify(rhs - Ds) == zeros(2)
assert simplify(rhs.subs(x, 1)) == eye(2)
for q in (2, 3, 4, 5, 7):
    f = F[q]
    for av in range(1, q):
        ai = f.inv[av]
        facs = [elem(2, 2, 1, f.neg[1]), elem(2, 1, 2, f.sub(1, ai)), elem(2, 2, 1, av), elem(2, 1, 2, f.sub(f.mul[ai][ai], ai))]
        assert prod_f(facs, f, 2) == diag((av, ai))
assert (f5.inv[2], f5.mul[3][3], f5.sub(1, 3), f5.sub(4, 3), f5.neg[1]) == (3, 4, 3, 1, 4)
done("grp.linear.eg-diagonal-matrix-as-transvections")

# ====================================================================================
# grp.linear.eg-reduce-a-matrix-in-sl3-f2
A3 = ((0, 1, 1), (1, 1, 0), (1, 0, 0))
assert det(A3, f2) == 1
m1 = mmul(elem(3, 1, 2, 1), A3, f2)
assert m1 == ((1, 0, 1), (1, 1, 0), (1, 0, 0))
m2 = mmul(elem(3, 3, 1, 1), mmul(elem(3, 2, 1, 1), m1, f2), f2)
assert m2 == ((1, 0, 1), (0, 1, 1), (0, 0, 1))
m3 = mmul(m2, elem(3, 1, 3, 1), f2)
assert m3 == ((1, 0, 0), (0, 1, 1), (0, 0, 1))
m4 = mmul(m3, elem(3, 2, 3, 1), f2)
assert m4 == ident(3)
assert prod_f([elem(3, 1, 2, 1), elem(3, 2, 1, 1), elem(3, 3, 1, 1), elem(3, 2, 3, 1), elem(3, 1, 3, 1)], f2, 3) == A3
done("grp.linear.eg-reduce-a-matrix-in-sl3-f2")

# ====================================================================================
# grp.linear.eg-counting-transvections


def count_formula(n, q):
    return (q ** n - 1) * (q ** (n - 1) - 1) // (q - 1)


for (n, q), expected in {(2, 2): 3, (2, 3): 8, (2, 4): 15, (2, 5): 24, (3, 2): 21, (3, 3): 104}.items():
    assert count_formula(n, q) == expected
    f = F[q]
    if (n, q) == (3, 3):
        # count pairs (u, f) with f(u) = 0 and divide by q - 1
        vecs = [v for v in product(range(q), repeat=n) if any(v)]
        pairs = sum(1 for u in vecs for fo in vecs if sum(x * y for x, y in zip(u, fo)) % q == 0)
        assert pairs // (q - 1) == expected and pairs % (q - 1) == 0
    else:
        assert sum(1 for g in sl(n, f) if is_transvection(g, f)) == expected
for n in (2, 3):
    G = sl(n, f2)
    assert {g for g in G if is_transvection(g, f2)} == {g for g in G if g != ident(n) and mmul(g, g, f2) == ident(n)}
# the formula is for every (n, q); only instances are checked, so the unit is not marked script
print("instances checked: grp.linear.eg-counting-transvections ((n, q) = (2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3))")

# ====================================================================================
# grp.linear.eg-euclid-on-a-matrix-of-sl2-z
A7 = ((7, 5), (4, 3))
assert idet(A7) == 1
e1 = imul(E12(-1), A7)
assert e1 == ((3, 2), (4, 3))
e2 = imul(E21(-1), e1)
assert e2 == ((3, 2), (1, 1))
e3 = imul(E12(-3), e2)
assert e3 == ((0, -1), (1, 1))
e4 = imul(E12(1), e3)
assert e4 == ((1, 0), (1, 1))
assert imul(E21(-1), e4) == I2
assert iprod(E21(-1), E12(1), E12(-3), E21(-1), E12(-1), A7) == I2
assert iprod(E12(1), E21(1), E12(2), E21(1)) == A7
mA = ((-7, -5), (-4, -3))
assert iprod(E21(-1), E12(1), E12(-3), E21(-1), E12(-1), mA) == ((-1, 0), (0, -1))
# Part 1 run on -A itself: -7 = 2 * (-4) + 1 gives E_12(-2) and the column (1, -4);
# -4 = (-4) * 1 + 0 gives E_21(4) and the column (1, 0); the matrix is E_12(1), and -I is not used
assert -7 == 2 * (-4) + 1 and -4 == (-4) * 1 + 0
used_mA, _ = euclid_reduce(mA)
assert imul(E12(-2), mA)[0][0] == 1 and imul(E12(-2), mA)[1][0] == -4
assert iprod(E21(4), E12(-2), mA) == E12(1)
assert used_mA == [E12(-2), E21(4), I2]
# the matrix with rows (-1, 0), (5, -1): 5 = (-5) * (-1) + 0, E_21(5) gives -I, then -I is used
B5 = ((-1, 0), (5, -1))
assert idet(B5) == 1 and 5 == (-5) * (-1) + 0
assert imul(E21(5), B5) == ((-1, 0), (0, -1))
used_B5, _ = euclid_reduce(B5)
assert used_B5 == [E21(5), ((-1, 0), (0, -1))]
done("grp.linear.eg-euclid-on-a-matrix-of-sl2-z")

# ====================================================================================
# grp.linear.false-sl2-always-perfect
xx, yy = elem(2, 1, 2, 1), elem(2, 2, 1, 1)
r = mmul(xx, yy, f2)
assert r == ((0, 1), (1, 1))
r2 = mmul(r, r, f2)
assert r2 == ((1, 1), (1, 0)) and mmul(r2, r, f2) == ident(2)
R = {ident(2), r, r2}
G2 = sl(2, f2)
assert len(G2) == 6 and len(R) == 3
assert all(mmul(mmul(g, h, f2), inverse(g, f2), f2) in R for g in G2 for h in R)
assert comm(xx, yy, f2) == r2
assert derived(G2, f2) == R
G3 = sl(2, f3)
assert len(G3) == 24
i_ = ((0, 2), (1, 0))
j_ = ((1, 1), (1, 2))
ij = mmul(i_, j_, f3)
assert ij == ((2, 1), (1, 1))
mI = ((2, 0), (0, 2))
assert mmul(i_, i_, f3) == mI and mmul(j_, j_, f3) == mI
assert mmul(j_, i_, f3) == mneg(ij, f3)
Q = {ident(2), mI, i_, mneg(i_, f3), j_, mneg(j_, f3), ij, mneg(ij, f3)}
assert len(Q) == 8 and all(mmul(g, h, f3) in Q for g in Q for h in Q)
trace0 = {g for g in G3 if f3.add[g[0][0]][g[1][1]] == 0}
assert len(trace0) == 6 and Q == trace0 | {ident(2), mI}
for g in G3:
    assert (mmul(g, g, f3) == mI) == (g in trace0)
assert all(mmul(mmul(g, h, f3), inverse(g, f3), f3) in Q for g in G3 for h in Q)
assert comm(elem(2, 1, 2, 1), elem(2, 2, 1, 1), f3) == i_
assert mmul(mmul(elem(2, 1, 2, 1), i_, f3), elem(2, 1, 2, 2), f3) == j_
assert derived(G3, f3) == Q
done("grp.linear.false-sl2-always-perfect")

# ====================================================================================
# grp.linear.false-transvections-conjugate-in-sl2
assert f3.squares() == {1}
cent = [g for g in G3 if mmul(g, elem(2, 1, 2, 1), f3) == mmul(elem(2, 1, 2, 1), g, f3)]
assert len(cent) == 6 and all(g[1][0] == 0 and g[0][0] == g[1][1] and g[0][0] in (1, 2) for g in cent)
cls = conj_class(elem(2, 1, 2, 1), G3, f3)
assert len(cls) == 4 and elem(2, 1, 2, 2) not in cls
assert sum(1 for g in G3 if is_transvection(g, f3)) == 8
print("instances checked: grp.linear.false-transvections-conjugate-in-sl2 (over F_3; the sentence on SL_2(R) is not checked)")

# ====================================================================================
# grp.linear.false-product-of-transvections-is-a-transvection
assert r != ident(2) and mmul(r, r, f2) != ident(2) and order(r, f2) == 3
assert all(order(t, f2) == 2 for t in G2 if is_transvection(t, f2))
assert not is_transvection(r, f2)
assert iprod(E12(1), E21(1)) == ((2, 1), (1, 1))
Mq = Matrix([[2, 1], [1, 1]])
assert Mq.trace() == 3
assert sorted(Mq.eigenvals().keys(), key=lambda e: float(e)) == sorted([(3 - Matrix([5]).applyfunc(lambda v: v ** Rational(1, 2))[0]) / 2, (3 + Matrix([5]).applyfunc(lambda v: v ** Rational(1, 2))[0]) / 2], key=lambda e: float(e))
assert (Mq - eye(2)).nullspace() == []
done("grp.linear.false-product-of-transvections-is-a-transvection")

# ====================================================================================
# grp.linear.false-unipotent-is-a-transvection
J = ((1, 1, 0), (0, 1, 1), (0, 0, 1))
NJ = msub(J, ident(3), f2)
fixed = [v for v in product(range(2), repeat=3) if all(sum(NJ[r][c] * v[c] for c in range(3)) % 2 == 0 for r in range(3))]
assert sorted(fixed) == [(0, 0, 0), (1, 0, 0)]
assert mmul(NJ, NJ, f2) == ((0, 0, 1), (0, 0, 0), (0, 0, 0))
J2 = mmul(J, J, f2)
assert J2 == ((1, 0, 1), (0, 1, 0), (0, 0, 1)) and J2 != ident(3)
assert order(J, f2) == 4 and not is_transvection(J, f2)
assert mmul(mmul(NJ, NJ, f2), NJ, f2) == ((0, 0, 0), (0, 0, 0), (0, 0, 0))  # J is unipotent
# a matrix whose only eigenvalue in F_2 is 1 but which is not unipotent
gu = ((1, 0, 0), (0, 0, 1), (0, 1, 1))
assert tuple(tuple(gu[i][j] for j in (1, 2)) for i in (1, 2)) == r  # the block is r of the false statement on perfectness
assert det(gu, f2) == 1 and tuple(gu[i][0] for i in range(3)) == (1, 0, 0)  # g e_1 = e_1
Ng = msub(gu, ident(3), f2)
assert tuple(tuple(Ng[i][j] for j in (1, 2)) for i in (1, 2)) == ((1, 1), (1, 0))
assert det(((1, 1), (1, 0)), f2) == 1
P_ = Ng
for _ in range(6):
    assert not is_zero(P_)
    P_ = mmul(P_, Ng, f2)
assert order(gu, f2) == 3
# characteristic polynomial of r is x^2 + x + 1 (trace 1, determinant 1 over F_2); of gu, (x - 1)(x^2 + x + 1)
assert (f2.add[r[0][0]][r[1][1]], det(r, f2)) == (1, 1)
xs = symbols("xs")
cp = [int(v) % 2 for v in (xs * eye(3) - Matrix(gu)).det().as_poly(xs).all_coeffs()]
assert cp == [int(v) % 2 for v in ((xs - 1) * (xs ** 2 + xs + 1)).as_poly(xs).all_coeffs()]
done("grp.linear.false-unipotent-is-a-transvection")

# ====================================================================================
# grp.linear.false-two-transvections-generate-sl2
f4 = F[4]
H4 = closure([elem(2, 1, 2, 1), elem(2, 2, 1, 1)], f4, 2)
assert len(H4) == 6 and all(x_ in (0, 1) for h in H4 for rr in h for x_ in rr)
assert len(sl(2, f4)) == 60
done("grp.linear.false-two-transvections-generate-sl2")

# ====================================================================================
# grp.linear.false-derived-subgroup-of-gl2-f2
assert set(gl(2, f2)) == set(G2)
assert len(derived(gl(2, f2), f2)) == 3
done("grp.linear.false-derived-subgroup-of-gl2-f2")

# ====================================================================================
# grp.linear.false-transvections-generate-gl
TG = closure([g for g in gl(2, f3) if is_transvection(g, f3)], f3, 2)
assert TG == set(G3) and diag((2, 1)) not in TG and det(diag((2, 1)), f3) == 2
done("grp.linear.false-transvections-generate-gl")

# ====================================================================================
# x.grp.linear.transvections.01
f7 = F[7]
A1 = ((3, 2), (5, 6))
assert det(A1, f7) == 1 and f7.inv[5] == 3
assert mmul(elem(2, 1, 2, 1), A1, f7) == ((1, 1), (5, 6))
assert mmul(elem(2, 2, 1, 2), ((1, 1), (5, 6)), f7) == ((1, 1), (0, 1))
assert prod_f([elem(2, 1, 2, 6), elem(2, 2, 1, 5), elem(2, 1, 2, 1)], f7, 2) == A1
assert mmul(elem(2, 2, 1, 5), elem(2, 1, 2, 1), f7) == ((1, 1), (5, 6))
A1b = ((4, 7), (1, 2))
assert idet(A1b) == 1
assert imul(E12(-4), A1b) == ((0, -1), (1, 2))
assert iprod(E21(-1), E12(1), E12(-4), A1b) == E12(1)
assert iprod(E12(3), E21(1), E12(1)) == A1b
assert iprod(E21(1), E12(1)) == ((1, 1), (1, 2))
done("x.grp.linear.transvections.01")

# ====================================================================================
# x.grp.linear.transvections.03 (instances)
assert [count_formula(2, 4), count_formula(2, 5), count_formula(3, 3), count_formula(4, 2)] == [15, 24, 104, 105]
for q in (2, 3, 4, 5, 7, 8, 9):
    f = F[q]
    G = sl(2, f)
    c = [g for g in G if mmul(g, elem(2, 1, 2, 1), f) == mmul(elem(2, 1, 2, 1), g, f)]
    assert len(c) == (q if q % 2 == 0 else 2 * q)
    assert len(G) == q * (q * q - 1)
    assert len(conj_class(elem(2, 1, 2, 1), G, f)) == len(G) // len(c)
print("instances checked: x.grp.linear.transvections.03 (q <= 9)")

# ====================================================================================
# x.grp.linear.transvections.09
for p in (2, 3, 5, 7):
    f = F[p]
    assert closure([elem(2, 1, 2, 1), elem(2, 2, 1, 1)], f, 2) == set(sl(2, f))
H9 = closure([elem(2, 1, 2, 1), elem(2, 2, 1, 1)], F[9], 2)
assert len(H9) == 24 and len(sl(2, F[9])) == 720 and all(x_ in (0, 1, 2) for h in H9 for rr in h for x_ in rr)
assert len(H4) == 6 and 60 // 6 == 10 and 720 // 24 == 30
for p in (2, 3):
    assert (p ** 2 * (p ** 4 - 1)) // (p * (p ** 2 - 1)) == p * (p ** 2 + 1)
for k in range(1, 21):
    for l in range(1, 21):
        if k != l:
            d_ = Rational(1, l) - Rational(1, k)
            assert 0 < abs(d_) < 1 and d_.q != 1
print("instances checked: x.grp.linear.transvections.09 (p = 2, 3, 5, 7; F_4, F_9; the coset arithmetic over Q for k, l <= 20)")

# ====================================================================================
# x.grp.linear.transvections.11


def derived_by_gens(gens, f):
    """G' as the normal closure of the commutators of a generating set of G."""
    n = len(gens[0])
    cs = {comm(x, y, f) for x in gens for y in gens}
    allc = set()
    for c in cs:
        allc |= conj_orbit(c, gens, f)
    return closure(list(allc), f, n)


def count_homs_to_cyclic(order_g, order_d, m):
    """Homomorphisms G -> C_m when G/G' is cyclic of order k: gcd(k, m) of them."""
    k = order_g // order_d
    return sum(1 for y in range(m) if (y * k) % m == 0)


# G/G' has order 2 for GL_2(F_2) and GL_2(F_3), hence is cyclic
assert len(derived(gl(2, F[2]), F[2])) == 3
assert count_homs_to_cyclic(6, 3, 4) == 2
D3 = derived(gl(2, F[3]), F[3])
assert D3 == set(sl(2, F[3]))
assert count_homs_to_cyclic(48, 24, 6) == 2
# GL_2(F_7): G' = SL_2(F_7), and G/G' is F_7^* through det, cyclic (3 has order 6)
gens7 = elementaries(2, f7) + [diag((3, 1))]
assert len(closure(gens7, f7, 2)) == 48 * 42
D7 = derived_by_gens(gens7, f7)
assert D7 == set(sl(2, f7))
assert sorted(pow(3, e, 7) for e in range(6)) == [1, 2, 3, 4, 5, 6]
assert [pow(3, e, 7) for e in range(1, 7)] == [3, 2, 6, 4, 5, 1]
# F_4^* = {1, w, w^2} is generated by w (stored as 2), and F_3^* has order 2: both cyclic
assert {1, 2, f4.mul[2][2]} == {1, 2, 3} and f4.mul[2][f4.mul[2][2]] == 1
assert [v for v in range(1, 3)] == [1, 2] and f3.mul[2][2] == 1  # F_3^* = {1, 2} = <2>, of order 2
assert count_homs_to_cyclic(48 * 42, 336, 4) == 2
# GL_2(F_4) -> C_6: G' = SL_2(F_4) of index 3, and G/G' is F_4^* through det, cyclic of order 3
D4 = derived(gl(2, f4), f4)
assert D4 == set(sl(2, f4)) and len(gl(2, f4)) == 180
assert count_homs_to_cyclic(180, 60, 6) == 3 == gcd(6, 3)
assert gcd(4, 1) == 1
# (b): the subgroups of F_7^* (brute force over subsets), one per divisor of 6
subs = [S for S in (frozenset(c) for k in range(1, 7) for c in combinations(range(1, 7), k))
        if 1 in S and all((x_ * y_) % 7 in S for x_ in S for y_ in S)]
assert len(subs) == 4
assert len(derived(gl(3, f2), f2)) == 168 and len(gl(3, f2)) == 168
assert sum(1 for d_ in range(1, 7) if 6 % d_ == 0) == 4
done("x.grp.linear.transvections.11")

# ====================================================================================
# x.grp.linear.transvections.13 (instances)
for q in (2, 3, 4, 5, 7):
    f = F[q]
    G = sl(2, f)
    gens = elementaries(2, f)
    cl = conj_orbit(elem(2, 1, 2, 1), gens, f)
    assert len(closure(list(cl), f, 2)) == len(G)
print("instances checked: x.grp.linear.transvections.13 (q <= 7)")

# ====================================================================================
# x.grp.linear.transvections.14
P = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
assert [tuple(P[r][c] for r in range(3)) for c in range(3)] == [(0, 1, 0), (0, 0, 1), (1, 0, 0)]
assert det(P, f2) == 1
Pi = inverse(P, f2)
assert mmul(mmul(P, elem(3, 1, 2, 1), f2), Pi, f2) == elem(3, 2, 3, 1)
assert mmul(mmul(P, elem(3, 2, 3, 1), f2), Pi, f2) == elem(3, 3, 1, 1)
assert comm(elem(3, 1, 2, 1), elem(3, 2, 3, 1), f2) == elem(3, 1, 3, 1)
assert comm(elem(3, 2, 3, 1), elem(3, 3, 1, 1), f2) == elem(3, 2, 1, 1)
assert comm(elem(3, 3, 1, 1), elem(3, 1, 2, 1), f2) == elem(3, 3, 2, 1)
assert len(closure([elem(3, 1, 2, 1), P], f2, 3)) == 168
G = sl(3, f2)
assert {order(g, f2) for g in G} == {1, 2, 3, 4, 7}
invols = [g for g in G if order(g, f2) == 2]
assert len(invols) == 21
assert max(len(closure([s_, t_], f2, 3)) for s_ in invols for t_ in invols) <= 14
done("x.grp.linear.transvections.14")

# ====================================================================================
# x.grp.linear.transvections.15 (instances)
for q in (2, 3, 4, 5, 7):
    f = F[q]
    G = sl(2, f)
    U = frozenset(elem(2, 1, 2, b_) for b_ in range(q))
    conjs = {frozenset(mmul(mmul(g, u, f), inverse(g, f), f) for u in U) for g in G}
    assert len(conjs) == q + 1
    assert all(sum(1 for u in S if is_transvection(u, f)) == q - 1 for S in conjs)
    assert {g for g in G if order(g, f) == f.p} == {g for g in G if is_transvection(g, f)}
print("instances checked: x.grp.linear.transvections.15 (q = 2, 3, 4, 5, 7)")

# ====================================================================================
# x.grp.linear.transvections.16
L = iprod(E21(4), E12(3), E21(2), E12(1))
assert iprod(E21(2), E12(1)) == ((1, 1), (2, 3))
assert iprod(E12(3), E21(2), E12(1)) == ((7, 10), (2, 3))
assert L == ((7, 10), (30, 43)) and idet(L) == 1
assert tuple(tuple(v % 5 for v in rr) for rr in L) == ((2, 0), (0, 3))
L2 = ((2, 5), (5, 13))
assert idet(L2) == 1 and tuple(tuple(v % 5 for v in rr) for rr in L2) == ((2, 0), (0, 3))
assert 2 % 5 not in (1, 4)
done("x.grp.linear.transvections.16")

# Connections: the matrix of Cohn over F[x, y] has determinant 1
xc, yc = symbols("xc yc")
assert (Matrix([[1 + xc * yc, xc ** 2], [-yc ** 2, 1 - xc * yc]]).det()).expand() == 1
print("checked: Connections, the determinant of the matrix over F[x, y]")

# front matter, the connection from grp.free.psl2z-is-free-product: T = S^(-1)(ST), E_21(1) = S^(-1) T^(-1) S
S_ = ((0, -1), (1, 0))
S_inv = ((0, 1), (-1, 0))
assert imul(S_, S_inv) == I2
ST = imul(S_, E12(1))
assert ST == ((0, -1), (1, 1))
assert imul(S_inv, ST) == E12(1)
assert iprod(S_inv, E12(-1), S_) == E21(1)
print("checked: front matter, the connection to grp.free.psl2z-is-free-product")

# ====================================================================================
# x.grp.linear.transvections.17


def lengths(G, gens, f):
    dist = {ident(2): 0}
    frontier = [ident(2)]
    k = 0
    while frontier:
        k += 1
        new = []
        for g in frontier:
            for t in gens:
                h = mmul(g, t, f)
                if h not in dist:
                    dist[h] = k
                    new.append(h)
        frontier = new
    assert len(dist) == len(G)
    return dist


for q, ell, elle, four in ((3, {0: 1, 1: 8, 2: 14, 3: 1}, {0: 1, 1: 4, 2: 8, 3: 10, 4: 1}, {((2, 0), (0, 2))}),
                           (5, {0: 1, 1: 24, 2: 94, 3: 1}, {0: 1, 1: 8, 2: 32, 3: 76, 4: 3},
                            {((2, 0), (0, 3)), ((3, 0), (0, 2)), ((4, 0), (0, 4))})):
    f = F[q]
    G = sl(2, f)
    T = [g for g in G if is_transvection(g, f)]
    d1 = lengths(G, T, f)
    assert dict(Counter(d1.values())) == ell
    assert [g for g, v in d1.items() if v == 3] == [mneg(ident(2), f)]
    d2 = lengths(G, elementaries(2, f), f)
    assert dict(Counter(d2.values())) == elle
    assert {g for g, v in d2.items() if v == 4} == four
for q in (5, 7):
    f = F[q]
    for g in sl(2, f):
        (a_, b_), (c_, d_) = g
        if c_ != 0:
            facs = [elem(2, 1, 2, f.div(f.sub(a_, 1), c_)), elem(2, 2, 1, c_), elem(2, 1, 2, f.div(f.sub(d_, 1), c_))]
            assert prod_f(facs, f, 2) == g
        if b_ != 0:
            facs = [elem(2, 2, 1, f.div(f.sub(d_, 1), b_)), elem(2, 1, 2, b_), elem(2, 2, 1, f.div(f.sub(a_, 1), b_))]
            assert prod_f(facs, f, 2) == g


def predicted_le(g):
    (a_, b_), (c_, d_) = g
    if g == ident(2):
        return 0
    if a_ == 1 and d_ == 1 and (b_ == 0) != (c_ == 0):
        return 1
    if b_ != 0 and c_ != 0 and 1 in (a_, d_):
        return 2
    if b_ == 0 and c_ == 0:
        return 4
    return 3


for q in (3, 4, 5, 7):
    f = F[q]
    G = sl(2, f)
    d2 = lengths(G, elementaries(2, f), f)
    assert all(d2[g] == predicted_le(g) for g in G)
    cnt = Counter(d2.values())
    assert (cnt[0], cnt[1], cnt[2], cnt[4]) == (1, 2 * (q - 1), 2 * (q - 1) ** 2, q - 2)
    # the two shapes of length 2, multiplied out
    for x_, y_ in product(range(1, q), repeat=2):
        assert mmul(elem(2, 1, 2, x_), elem(2, 2, 1, y_), f) == ((f.add[1][f.mul[x_][y_]], x_), (y_, 1))
        assert mmul(elem(2, 2, 1, y_), elem(2, 1, 2, x_), f) == ((1, x_), (y_, f.add[1][f.mul[x_][y_]]))
# parts (b) and (c) state conjectures over every field; only instances are checked
print("instances checked: x.grp.linear.transvections.17 (the distributions over F_3 and F_5; the characterisation of l_e over F_3, F_4, F_5, F_7)")
