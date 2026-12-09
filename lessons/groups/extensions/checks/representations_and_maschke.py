"""Checks of the concrete claims in 10-representations-and-maschke.md.

Run from the cluster directory: python3 checks/representations_and_maschke.py
Plain Python, exact arithmetic only (fractions, integers modulo a prime, and the two
quadratic fields Q(i) and Q(w), w a primitive cube root of unity).

Conventions of the lesson:
- Permutations are tuples p with p[i] the image of i (points from 0 here, from 1 in the
  lesson) and compose right to left: mul(p, q)(i) = p(q(i)).
- A group acting on a finite set X acts on the space with basis e_x by g.e_x = e_{g.x}.
  The matrix of g therefore has a 1 in row g.x of column x, and (g.v)_x = v_{g^-1.x}.
- Matrices are tuples of rows and act on column vectors.
"""
from fractions import Fraction as Fr
from itertools import permutations, product


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------------------
# Fields: Fraction, integers mod p, and Q(theta) with theta^2 = -b*theta - c
# ---------------------------------------------------------------------------------------

class Mod:
    __slots__ = ("v", "p")

    def __init__(self, v, p):
        self.v, self.p = v % p, p

    def _c(self, o):
        return o if isinstance(o, Mod) else Mod(o, self.p)

    def __add__(self, o): return Mod(self.v + self._c(o).v, self.p)
    __radd__ = __add__
    def __sub__(self, o): return Mod(self.v - self._c(o).v, self.p)
    def __rsub__(self, o): return Mod(self._c(o).v - self.v, self.p)
    def __mul__(self, o): return Mod(self.v * self._c(o).v, self.p)
    __rmul__ = __mul__
    def __neg__(self): return Mod(-self.v, self.p)
    def __truediv__(self, o): return Mod(self.v * pow(self._c(o).v, -1, self.p), self.p)
    def __eq__(self, o): return self.v == self._c(o).v
    def __hash__(self): return hash(self.v)
    def __repr__(self): return str(self.v)


def quad(b, c):
    """The field Q[t]/(t^2 + b t + c), for an irreducible polynomial; elements x + y t."""
    class Q2:
        __slots__ = ("x", "y")

        def __init__(self, x, y=0):
            if isinstance(x, Q2):
                x, y = x.x, x.y
            self.x, self.y = Fr(x), Fr(y)

        @staticmethod
        def _c(o):
            return o if isinstance(o, Q2) else Q2(o)

        def __add__(self, o): o = self._c(o); return Q2(self.x + o.x, self.y + o.y)
        __radd__ = __add__
        def __sub__(self, o): o = self._c(o); return Q2(self.x - o.x, self.y - o.y)
        def __rsub__(self, o): return self._c(o) - self
        def __neg__(self): return Q2(-self.x, -self.y)

        def __mul__(self, o):
            o = self._c(o)
            # (x + y t)(u + v t) = xu + (xv + yu) t + yv t^2, t^2 = -b t - c
            yv = self.y * o.y
            return Q2(self.x * o.x - c * yv, self.x * o.y + self.y * o.x - b * yv)
        __rmul__ = __mul__

        def conj(self):
            # the other root of t^2 + b t + c is -b - t
            return Q2(self.x - b * self.y, -self.y)

        def __truediv__(self, o):
            o = self._c(o)
            n = o * o.conj()
            assert n.y == 0 and n.x != 0
            m = self * o.conj()
            return Q2(m.x / n.x, m.y / n.x)

        def __eq__(self, o): o = self._c(o); return self.x == o.x and self.y == o.y
        def __hash__(self): return hash((self.x, self.y))
        def __repr__(self): return f"({self.x}+{self.y}t)"
    return Q2


Gi = quad(0, 1)      # Q(i): t = i, t^2 = -1
Ew = quad(1, 1)      # Q(w): t = w, t^2 = -t - 1
I_ = Gi(0, 1)
W_ = Ew(0, 1)
assert I_ * I_ == -1 and W_ * W_ * W_ == 1 and W_ != 1 and 1 + W_ + W_ * W_ == 0

# ---------------------------------------------------------------------------------------
# Matrices and vectors
# ---------------------------------------------------------------------------------------

def mat(rows, conv=Fr):
    return tuple(tuple(conv(x) for x in r) for r in rows)


def mm(a, b):
    return tuple(tuple(sum((a[i][k] * b[k][j] for k in range(len(b))), start=a[0][0] * 0)
                       for j in range(len(b[0]))) for i in range(len(a)))


def mv(a, v):
    return tuple(sum((a[i][k] * v[k] for k in range(len(v))), start=a[0][0] * 0) for i in range(len(a)))


def madd(a, b):
    return tuple(tuple(x + y for x, y in zip(r, s)) for r, s in zip(a, b))


def mscale(c, a):
    return tuple(tuple(c * x for x in r) for r in a)


def transpose(a):
    return tuple(zip(*a))


def ident(n, one=Fr(1)):
    return tuple(tuple(one if i == j else one * 0 for j in range(n)) for i in range(n))


def mpow(a, k):
    out = ident(len(a), a[0][0] * 0 + 1)
    for _ in range(k):
        out = mm(out, a)
    return out


def rank(rows):
    """Rank by Gaussian elimination over whatever field the entries lie in."""
    rows = [list(r) for r in rows]
    r = 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = (rows[r][c] * 0 + 1) / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def inverse(a):
    n = len(a)
    one = a[0][0] * 0 + 1
    rows = [list(a[i]) + [one if i == j else one * 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if rows[i][c] != 0)
        rows[c], rows[piv] = rows[piv], rows[c]
        inv = one / rows[c][c]
        rows[c] = [x * inv for x in rows[c]]
        for i in range(n):
            if i != c and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[c])]
    return tuple(tuple(r[n:]) for r in rows)


def commutant_dim(mats):
    """Dimension of the space of matrices X with X A = A X for every A in mats."""
    n = len(mats[0])
    zero = mats[0][0][0] * 0
    eqs = []
    for a in mats:
        for i in range(n):
            for j in range(n):
                # (XA - AX)_{ij} = sum_k X_{ik} A_{kj} - A_{ik} X_{kj}
                row = [zero] * (n * n)
                for k in range(n):
                    row[i * n + k] = row[i * n + k] + a[k][j]
                    row[k * n + j] = row[k * n + j] - a[i][k]
                eqs.append(row)
    return n * n - rank(eqs)


# ---------------------------------------------------------------------------------------
# Permutations and permutation representations
# ---------------------------------------------------------------------------------------

def pmul(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def perm_matrix(p, conv=Fr):
    n = len(p)
    return tuple(tuple(conv(1) if p[j] == i else conv(0) for j in range(n)) for i in range(n))


def generate(gens, mul):
    elts = list(dict.fromkeys(gens))
    seen = set(elts)
    i = 0
    while i < len(elts):
        for g in gens:
            x = mul(elts[i], g)
            if x not in seen:
                seen.add(x)
                elts.append(x)
        i += 1
    return elts


def regular_perms(elts, mul):
    """Left multiplication by each element, as a permutation of range(len(elts))."""
    idx = {x: k for k, x in enumerate(elts)}
    return {g: tuple(idx[mul(g, x)] for x in elts) for g in elts}


S3 = list(permutations(range(3)))
assert len(S3) == 6
t12, t23, c123 = (1, 0, 2), (0, 2, 1), (1, 2, 0)


def is_hom(elts, mul, rho):
    return all(rho[mul(g, h)] == mm(rho[g], rho[h]) for g in elts for h in elts)


# ---------------------------------------------------------------------------------------
# Subspaces of F_p^n by brute force
# ---------------------------------------------------------------------------------------

def vectors(p, n):
    return [tuple(Mod(x, p) for x in v) for v in product(range(p), repeat=n)]


def span_fp(gens, p, n):
    zero = tuple(Mod(0, p) for _ in range(n))
    sp = {zero}
    for g in gens:
        sp = {tuple(a + c * b for a, b in zip(v, g)) for v in sp for c in range(p)}
    return frozenset(sp)


def all_subspaces(p, n):
    vs = vectors(p, n)
    zero = vs[0]
    subs = {frozenset([zero])}
    frontier = set(subs)
    while frontier:
        new = set()
        for s in frontier:
            for v in vs:
                if v not in s:
                    t = frozenset(tuple(a + c * b for a, b in zip(u, v)) for u in s for c in range(p))
                    if t not in subs:
                        new.add(t)
        subs |= new
        frontier = new
    return subs


def invariant(sub, mats):
    return all(mv(m, v) in sub for m in mats for v in sub)


def dim_fp(sub, p):
    d, size = 0, len(sub)
    while size > 1:
        size //= p
        d += 1
    return d


def complements(sub, subs, p, n):
    zero = frozenset([tuple(Mod(0, p) for _ in range(n))])
    return [u for u in subs if (sub & u) == zero and len(sub) * len(u) == p ** n]


def to_mod(m, p):
    return tuple(tuple(Mod(int(x), p) for x in r) for r in m)


# =======================================================================================
# grp.extensions.pair-permuting-coordinates
# =======================================================================================
rho3 = {s: perm_matrix(s) for s in S3}
assert is_hom(S3, pmul, rho3)
# sigma.e_i = e_sigma(i), and (sigma.v)_i = v_{sigma^-1(i)}
v = (Fr(5), Fr(7), Fr(11))
for s in S3:
    assert mv(rho3[s], v) == tuple(v[pinv(s)[i]] for i in range(3))
# the six images of (a, b, c) listed in the lesson, for the 3-cycle and a transposition
assert mv(rho3[c123], v) == (v[2], v[0], v[1])          # (1 2 3).(a, b, c) = (c, a, b)
assert mv(rho3[t12], v) == (v[1], v[0], v[2])
assert mv(rho3[(2, 1, 0)], v) == (v[2], v[1], v[0])        # (1 3)
assert mv(rho3[t23], v) == (v[0], v[2], v[1])              # (2 3)
assert mv(rho3[(2, 0, 1)], v) == (v[1], v[2], v[0])        # (1 3 2).(a, b, c) = (b, c, a)
assert pmul(c123, (2, 0, 1)) == (0, 1, 2)
ones3 = (Fr(1),) * 3
for s in S3:
    assert mv(rho3[s], ones3) == ones3
    for w in [(Fr(1), Fr(-1), Fr(0)), (Fr(0), Fr(1), Fr(-1))]:
        assert sum(mv(rho3[s], w)) == 0
avg3 = mat([[0] * 3] * 3)
for s in S3:
    avg3 = madd(avg3, rho3[s])
avg3 = mscale(Fr(1, 6), avg3)
assert avg3 == mat([[Fr(1, 3)] * 3] * 3)
assert mv(avg3, (Fr(3), Fr(0), Fr(0))) == ones3
assert mv(avg3, (Fr(1), Fr(2), Fr(6))) == (Fr(3),) * 3
C2 = [(0, 1), (1, 0)]
rho2 = {s: perm_matrix(s) for s in C2}
assert is_hom(C2, pmul, rho2)
avg2 = mscale(Fr(1, 2), madd(rho2[C2[0]], rho2[C2[1]]))
assert avg2 == mat([[Fr(1, 2)] * 2] * 2)
assert mv(avg2, (Fr(5), Fr(1))) == (Fr(3), Fr(3))
assert mv(rho2[C2[1]], (Fr(1), Fr(-1))) == (Fr(-1), Fr(1))
done("grp.extensions.pair-permuting-coordinates")

# =======================================================================================
# grp.extensions.linear-representation: the permutation and regular representations
# are homomorphisms (instances), and h.e_g = e_{hg}
# =======================================================================================
for elts in (S3, [c for c in permutations(range(4)) if c in
                  generate([(1, 2, 3, 0)], pmul)]):
    reg = regular_perms(elts, pmul)
    rr = {g: perm_matrix(reg[g]) for g in elts}
    assert is_hom(elts, pmul, rr)
    for h in elts:
        for k, g in enumerate(elts):
            e_g = tuple(Fr(1) if j == k else Fr(0) for j in range(len(elts)))
            image = mv(rr[h], e_g)
            assert image.index(1) == elts.index(pmul(h, g)) and sum(image) == 1
    # faithful: different elements give different matrices
    assert len(set(rr.values())) == len(elts)
done("grp.extensions.linear-representation (instances: regular representations of S3 and C4)")

# =======================================================================================
# grp.extensions.eg-standard-representation-of-s3
# =======================================================================================
# basis of the plane of sum 0: b1 = e1 - e2, b2 = e2 - e3
def plane_matrix(s, conv=Fr):
    m = perm_matrix(s)
    cols = []
    for b in [(1, -1, 0), (0, 1, -1)]:
        x = mv(m, tuple(Fr(t) for t in b))
        # x = alpha*b1 + beta*b2 with alpha = x[0], beta = -x[2]
        alpha, beta = x[0], -x[2]
        assert (alpha, beta - alpha, -beta) == x
        cols.append((alpha, beta))
    return tuple(tuple(conv(cols[j][i]) for j in range(2)) for i in range(2))


std = {s: plane_matrix(s) for s in S3}
assert is_hom(S3, pmul, std)
assert std[t12] == mat([[-1, 1], [0, 1]]) and std[t23] == mat([[1, 0], [1, -1]])
# eigenvectors of (1 2) in the plane and their images under (2 3)
assert mv(rho3[t12], (Fr(1), Fr(1), Fr(-2))) == (Fr(1), Fr(1), Fr(-2))
assert mv(rho3[t12], (Fr(1), Fr(-1), Fr(0))) == (Fr(-1), Fr(1), Fr(0))
assert mv(rho3[t23], (Fr(1), Fr(1), Fr(-2))) == (Fr(1), Fr(-2), Fr(1))
assert mv(rho3[t23], (Fr(1), Fr(-1), Fr(0))) == (Fr(1), Fr(0), Fr(-1))
# irreducible over C: the commutant is one-dimensional (a rank computed over Q is the rank over C)
assert commutant_dim(list(std.values())) == 1
assert commutant_dim(list(rho3.values())) == 2
done("grp.extensions.eg-standard-representation-of-s3")

# =======================================================================================
# grp.extensions.eg-averaging-a-projection
# =======================================================================================
# pi0(v) = v - (v1 + v2 + v3) e3: the projection onto the plane of sum 0 along the line of e3
pi0 = mat([[1, 0, 0], [0, 1, 0], [-1, -1, 0]])
assert mm(pi0, pi0) == pi0
assert mv(pi0, (Fr(0), Fr(0), Fr(1))) == (Fr(0),) * 3
for w in [(Fr(1), Fr(-1), Fr(0)), (Fr(0), Fr(1), Fr(-1))]:
    assert mv(pi0, w) == w
assert any(mm(rho3[s], pi0) != mm(pi0, rho3[s]) for s in S3)           # pi0 is not a homomorphism
assert mm(rho3[t23], pi0) != mm(pi0, rho3[t23])
e2_ = (Fr(0), Fr(1), Fr(0))
assert mv(pi0, mv(rho3[t23], e2_)) == (Fr(0),) * 3                       # pi0((2 3).e2) = pi0(e3) = 0
assert mv(rho3[t23], mv(pi0, e2_)) == (Fr(0), Fr(-1), Fr(1))             # (2 3).pi0(e2) = e3 - e2
pi = mat([[0] * 3] * 3)
for s in S3:
    pi = madd(pi, mm(mm(rho3[s], pi0), rho3[pinv(s)]))
pi = mscale(Fr(1, 6), pi)
assert pi == madd(ident(3), mscale(Fr(-1, 3), mat([[1] * 3] * 3)))     # pi(v) = v - (sum v / 3)(1,1,1)
assert mm(pi, pi) == pi and all(mm(rho3[s], pi) == mm(pi, rho3[s]) for s in S3)
assert mv(pi, ones3) == (Fr(0),) * 3 and rank(pi) == 2
done("grp.extensions.eg-averaging-a-projection")

# =======================================================================================
# grp.extensions.eg-invariant-inner-product-for-an-element-of-order-three
# and grp.extensions.false-schur-scalar-over-any-field
# =======================================================================================
M = mat([[0, -1], [1, -1]])
M2 = mm(M, M)
assert M2 == mat([[-1, 1], [-1, 0]]) and mm(M2, M) == ident(2)
assert mm(transpose(M), M) == mat([[1, -1], [-1, 2]]) != ident(2)       # M does not preserve the dot product
assert mm(transpose(M2), M2) == mat([[2, -1], [-1, 1]])
S = madd(madd(ident(2), mm(transpose(M), M)), mm(transpose(M2), M2))
assert S == mat([[4, -2], [-2, 4]])
assert mm(mm(transpose(M), S), M) == S
# perpendicular of the line through (1, 0) for the form S: 4x - 2y = 0, spanned by (1, 2)
assert mv(S, (Fr(1), Fr(0))) == (Fr(4), Fr(-2)) and 4 * 1 - 2 * 2 == 0
done("grp.extensions.eg-invariant-inner-product-for-an-element-of-order-three")

# characteristic polynomial of M is x^2 + x + 1: trace -1, determinant 1, discriminant -3 < 0
assert M[0][0] + M[1][1] == -1 and M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1
assert (-1) ** 2 - 4 * 1 == -3
assert madd(madd(M2, M), ident(2)) == mat([[0, 0], [0, 0]])
assert M != mscale(M[0][0], ident(2))                                    # M is not a scalar matrix
assert commutant_dim([M]) == 2                                           # the commutant is spanned by I and M
# over Q(w) the eigenvalues are w and w^2, with eigenvectors (1, -w) and (1, -w^2)
Mw = mat([[0, -1], [1, -1]], Ew)
for lam in (W_, W_ * W_):
    assert mv(Mw, (Ew(1), -lam)) == (lam, -lam * lam)
# a representation of C2 over a field of characteristic not 2: v = (v + tv)/2 + (v - tv)/2
T2 = mat([[0, 1], [1, 0]])
half = Fr(1, 2)
assert madd(mscale(half, madd(ident(2), T2)), mscale(half, madd(ident(2), mscale(-1, T2)))) == ident(2)
done("grp.extensions.false-schur-scalar-over-any-field")

# =======================================================================================
# grp.extensions.eg-regular-representation-of-c3-over-three-fields
# =======================================================================================
C3 = generate([c123], pmul)
assert len(C3) == 3
shift = perm_matrix(regular_perms(C3, pmul)[c123])     # the matrix of c in the basis e_e, e_c, e_c^2
assert mv(shift, (Fr(1), Fr(0), Fr(0))) == (Fr(0), Fr(1), Fr(0))
# over C (computed in Q(w)): v_k = e_e + w^-k e_c + w^-2k e_c^2 has c.v_k = w^k v_k
shift_w = tuple(tuple(Ew(x) for x in r) for r in shift)
w_inv = W_ * W_
for k in range(3):
    wk = [Ew(1), W_, W_ * W_][k]
    wmk = [Ew(1), w_inv, W_][k]
    vk = (Ew(1), wmk, wmk * wmk)
    assert mv(shift_w, vk) == tuple(wk * x for x in vk)
# over Q: on the plane of sum 0, basis b1 = e_e - e_c, b2 = e_c - e_c^2, c has matrix M above
assert mv(shift, (Fr(1), Fr(-1), Fr(0))) == (Fr(0), Fr(1), Fr(-1))                  # c.b1 = b2
assert mv(shift, (Fr(0), Fr(1), Fr(-1))) == (Fr(-1), Fr(0), Fr(1))                  # c.b2 = -b1 - b2
# x^2 + x + 1 has no rational root (a rational root of a monic integer polynomial is an integer dividing 1)
assert all(x * x + x + 1 != 0 for x in (1, -1))
# over F_3: exactly four invariant subspaces, of dimensions 0, 1, 2, 3, forming a chain
shift3 = to_mod(shift, 3)
subs = all_subspaces(3, 3)
assert len(subs) == 1 + 13 + 13 + 1
inv = sorted((s for s in subs if invariant(s, [shift3])), key=len)
assert [dim_fp(s, 3) for s in inv] == [0, 1, 2, 3]
N3 = madd(shift3, mscale(Mod(-1, 3), to_mod(ident(3), 3)))
N3sq = mm(N3, N3)
assert mm(N3sq, N3) == to_mod(mat([[0] * 3] * 3), 3)                    # N^3 = 0
assert mv(N3sq, (Mod(1, 3), Mod(0, 3), Mod(0, 3))) == (Mod(1, 3),) * 3  # N^2 e_e = s
assert frozenset(v for v in vectors(3, 3) if mv(N3, v) == (Mod(0, 3),) * 3) == inv[1]
assert frozenset(v for v in vectors(3, 3) if mv(N3sq, v) == (Mod(0, 3),) * 3) == inv[2]
assert all(inv[i] < inv[i + 1] for i in range(3))
assert inv[1] == span_fp([(Mod(1, 3),) * 3], 3, 3)
assert inv[2] == frozenset(v for v in vectors(3, 3) if sum(v, Mod(0, 3)) == 0)
done("grp.extensions.eg-regular-representation-of-c3-over-three-fields")

# =======================================================================================
# grp.extensions.maschke-converse: instances
# =======================================================================================
def converse_instance(elts, mul, p):
    reg = regular_perms(elts, mul)
    mats = [to_mod(perm_matrix(reg[g]), p) for g in elts]
    n = len(elts)
    count = 0
    for w in vectors(p, n):
        if sum(w, Mod(0, p)) == 0:
            continue
        line = span_fp([w], p, n)
        assert not invariant(line, mats)        # no invariant line outside the sum-zero subspace
        count += 1
    assert count == p ** n - p ** (n - 1)
    # the fixed vectors are the multiples of the all-ones vector
    fixed = [w for w in vectors(p, n) if all(mv(m, w) == w for m in mats)]
    assert set(fixed) == set(span_fp([(Mod(1, p),) * n], p, n))


V4 = generate([(1, 0, 3, 2), (2, 3, 0, 1)], pmul)
C4 = generate([(1, 2, 3, 0)], pmul)
assert len(V4) == 4 and len(C4) == 4
converse_instance(C2, pmul, 2)
converse_instance(C3, pmul, 3)
converse_instance(V4, pmul, 2)
converse_instance(C4, pmul, 2)
converse_instance(S3, pmul, 2)
converse_instance(S3, pmul, 3)
done("grp.extensions.maschke-converse (instances: C2, V4, C4, S3 over F_2; C3, S3 over F_3)")

# =======================================================================================
# grp.extensions.false-maschke-in-any-characteristic
# =======================================================================================
swap2 = to_mod(perm_matrix((1, 0)), 2)
subs = all_subspaces(2, 2)
lines = [s for s in subs if len(s) == 2]
assert len(lines) == 3
inv_lines = [s for s in lines if invariant(s, [swap2])]
assert inv_lines == [span_fp([(Mod(1, 2), Mod(1, 2))], 2, 2)]
assert complements(inv_lines[0], [s for s in subs if invariant(s, [swap2])], 2, 2) == []
done("grp.extensions.false-maschke-in-any-characteristic")

# =======================================================================================
# grp.extensions.false-maschke-for-infinite-groups
# =======================================================================================
def shear(n):
    return mat([[1, n], [0, 1]])


assert all(mm(shear(a), shear(b)) == shear(a + b) for a in range(-6, 7) for b in range(-6, 7))
assert mv(shear(1), (Fr(1), Fr(0))) == (Fr(1), Fr(0))
# shear(1) - I has rank 1 and kills exactly the multiples of e1, and 1 is its only eigenvalue
N = madd(shear(1), mscale(-1, ident(2)))
assert N == mat([[0, 1], [0, 0]]) and rank(N) == 1 and mm(N, N) == mat([[0, 0], [0, 0]])
done("grp.extensions.false-maschke-for-infinite-groups (instances: |m|, |n| <= 6)")

# =======================================================================================
# grp.extensions.false-invariant-complement-is-unique
# =======================================================================================
neg = mat([[-1, 0], [0, -1]])
assert mm(neg, neg) == ident(2)
for u in [(Fr(0), Fr(1)), (Fr(1), Fr(1))]:
    assert mv(neg, u) == tuple(-x for x in u)                  # each line is invariant
    assert rank([(Fr(1), Fr(0)), u]) == 2                      # and is a complement of the line of e1
# the vectors v - g.v used for the pair: they span the plane, and the line, of sum 0
w0 = (Fr(1), Fr(-1), Fr(0))
d1 = tuple(a - b for a, b in zip(w0, mv(rho3[t12], w0)))
d2 = tuple(a - b for a, b in zip(w0, mv(rho3[(2, 1, 0)], w0)))
assert d1 == (Fr(2), Fr(-2), Fr(0)) and d2 == (Fr(1), Fr(0), Fr(-1)) and rank([d1, d2]) == 2
assert tuple(a - b for a, b in zip((Fr(1), Fr(-1)), mv(rho2[C2[1]], (Fr(1), Fr(-1))))) == (Fr(2), Fr(-2))
done("grp.extensions.false-invariant-complement-is-unique")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.01: c -> J over Q, C, F_2, F_3, F_5
# =======================================================================================
J = mat([[0, -1], [1, 0]])
assert mpow(J, 2) == mscale(-1, ident(2)) and mpow(J, 4) == ident(2)
# over Q: x^2 + 1 has no rational root; over C: eigenvectors (1, -i) and (1, i)
Ji = mat([[0, -1], [1, 0]], Gi)
assert mv(Ji, (Gi(1), -I_)) == (I_, Gi(1)) == tuple(I_ * x for x in (Gi(1), -I_))
assert mv(Ji, (Gi(1), I_)) == tuple(-I_ * x for x in (Gi(1), I_))
counts = {}
for p in (2, 3, 5):
    Jp = to_mod(J, p)
    lines = [s for s in all_subspaces(p, 2) if len(s) == p]
    assert len(lines) == p + 1
    counts[p] = [s for s in lines if invariant(s, [Jp])]
assert [len(counts[p]) for p in (2, 3, 5)] == [1, 0, 2]
assert counts[2] == [span_fp([(Mod(1, 2), Mod(1, 2))], 2, 2)]
assert set(counts[5]) == {span_fp([(Mod(1, 5), Mod(2, 5))], 5, 2), span_fp([(Mod(1, 5), Mod(3, 5))], 5, 2)}
# the eigenvalue on the line through (1, y) is -y: J(1, y) = (-y, 1) = -y (1, y) when y^2 = -1
assert (2 * 2 + 1) % 5 == 0 and (3 * 3 + 1) % 5 == 0
assert all((x * x + 1) % 3 != 0 for x in range(3))
done("x.grp.extensions.representations-and-maschke.01")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.03: S3 on F_3^3
# =======================================================================================
mats33 = [to_mod(perm_matrix(s), 3) for s in S3]
subs = all_subspaces(3, 3)
inv = sorted((s for s in subs if invariant(s, mats33)), key=len)
L3 = span_fp([(Mod(1, 3),) * 3], 3, 3)
S3plane = frozenset(v for v in vectors(3, 3) if sum(v, Mod(0, 3)) == 0)
assert inv == [inv[0], L3, S3plane, inv[3]] and len(inv) == 4 and len(inv[0]) == 1 and len(inv[3]) == 27
assert L3 < S3plane
assert complements(S3plane, inv, 3, 3) == [] and complements(L3, inv, 3, 3) == []
done("x.grp.extensions.representations-and-maschke.03")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.05: fixed vectors of p-groups over F_p (instances)
# =======================================================================================
def unitriangular(p):
    out = []
    for a, b, c in product(range(p), repeat=3):
        out.append(tuple(tuple(Mod(x, p) for x in r) for r in ((1, a, b), (0, 1, c), (0, 0, 1))))
    return out


for p in (2, 3):
    U = unitriangular(p)
    assert len(U) == p ** 3
    fixed = [v for v in vectors(p, 3) if all(mv(g, v) == v for g in U)]
    assert len(fixed) % p == 0 and len(fixed) >= p
for elts, p in ((C2, 2), (V4, 2), (C4, 2), (C3, 3)):
    mats = [to_mod(perm_matrix(g), p) for g in elts]
    fixed = [v for v in vectors(p, len(elts[0])) if all(mv(g, v) == v for g in mats)]
    assert len(fixed) % p == 0 and len(fixed) >= p
done("x.grp.extensions.representations-and-maschke.05 (instances only)")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.07: S3 on C^3, and the regular representation of C4
# =======================================================================================
# S3 on C^3 = line of constants + plane of sum 0, the plane irreducible (asserted above)
assert commutant_dim(list(std.values())) == 1
c4 = (1, 2, 3, 0)
C4 = [tuple(range(4)), c4, pmul(c4, c4), pmul(c4, pmul(c4, c4))]       # e, c, c^2, c^3 in this order
shift4 = tuple(tuple(Gi(x) for x in r) for r in perm_matrix(regular_perms(C4, pmul)[c4]))
powers_i = [Gi(1), I_, Gi(-1), -I_]
vks = []
for k in range(4):
    vk = tuple(powers_i[(-j * k) % 4] for j in range(4))
    assert mv(shift4, vk) == tuple(powers_i[k] * x for x in vk)
    vks.append(vk)
assert vks[0] == (Gi(1),) * 4
assert vks[1] == (Gi(1), -I_, Gi(-1), I_)
assert vks[2] == (Gi(1), Gi(-1), Gi(1), Gi(-1))
assert vks[3] == (Gi(1), I_, Gi(-1), -I_)
assert rank(vks) == 4
done("x.grp.extensions.representations-and-maschke.07")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.08: the sum without the division, C2 on F_2^2
# =======================================================================================
p0 = to_mod(mat([[0, 1], [0, 1]]), 2)                      # (x, y) -> (y, y)
assert mm(p0, p0) == p0 and mv(p0, (Mod(1, 2), Mod(1, 2))) == (Mod(1, 2), Mod(1, 2))
assert mv(p0, (Mod(1, 2), Mod(0, 2))) == (Mod(0, 2), Mod(0, 2))
sig = madd(p0, mm(mm(swap2, p0), swap2))
assert sig == to_mod(mat([[1, 1], [1, 1]]), 2)
ker = frozenset(v for v in vectors(2, 2) if mv(sig, v) == (Mod(0, 2), Mod(0, 2)))
assert ker == span_fp([(Mod(1, 2), Mod(1, 2))], 2, 2)
done("x.grp.extensions.representations-and-maschke.08")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.09: one-dimensional representations
# =======================================================================================
def derived_index(elts, mul, inv):
    comms = {mul(mul(a, b), mul(inv(a), inv(b))) for a in elts for b in elts}
    d = generate(list(comms), mul)
    assert len(elts) % len(d) == 0
    return len(elts) // len(d), len(d)


S4 = list(permutations(range(4)))


def sign(p):
    return (-1) ** sum(1 for i in range(len(p)) for j in range(i) if p[j] > p[i])


A4 = [p for p in S4 if sign(p) == 1]
D4 = generate([(1, 2, 3, 0), (0, 3, 2, 1)], pmul)
qi = mat([[I_, 0], [0, -I_]], Gi)
qj = mat([[0, 1], [-1, 0]], Gi)
Q8 = generate([qi, qj], mm)
assert len(A4) == 12 and len(D4) == 8 and len(Q8) == 8
assert derived_index(S3, pmul, pinv) == (2, 3)
assert derived_index(A4, pmul, pinv) == (3, 4)
assert derived_index(D4, pmul, pinv) == (4, 2)
assert derived_index(Q8, mm, inverse) == (4, 2)
done("x.grp.extensions.representations-and-maschke.09")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.10: [[1,1],[0,1]] over F_p
# =======================================================================================
for p in (2, 3, 5, 7, 11):
    u = to_mod(mat([[1, 1], [0, 1]]), p)
    one = to_mod(ident(2), p)
    orders = [k for k in range(1, p + 1) if mpow(u, k) == one]
    assert orders == [p]
    assert all(mpow(u, k) == to_mod(mat([[1, k], [0, 1]]), p) for k in range(p + 1))
    # (u - 1)^2 = 0 and u != 1: the only eigenvalue is 1 and u is not the identity
    n_ = madd(u, mscale(Mod(-1, p), one))
    assert mm(n_, n_) == to_mod(mat([[0, 0], [0, 0]]), p) and u != one
    # the order of GL_2(F_p) is p (p-1)^2 (p+1), divisible by p exactly once
    order_gl2 = (p * p - 1) * (p * p - p)
    assert order_gl2 == p * (p - 1) ** 2 * (p + 1) and order_gl2 % p == 0 and (order_gl2 // p) % p != 0
done("x.grp.extensions.representations-and-maschke.10 (instances: p <= 11)")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.12: Q8 in GL_2(C)
# =======================================================================================
minus = mscale(Gi(-1), ident(2, Gi(1)))
qk = mm(qi, qj)
assert mm(qi, qi) == minus and mm(qj, qj) == minus and mm(qk, qk) == minus
assert qk == mat([[0, I_], [I_, 0]], Gi) and mm(qj, qi) == mscale(Gi(-1), qk)
assert mm(qj, qk) == qi and mm(qk, qi) == qj


def order(g, mul, e):
    k, x = 1, g
    while x != e:
        x, k = mul(x, g), k + 1
    return k


e2 = ident(2, Gi(1))
assert sorted(order(g, mm, e2) for g in Q8) == [1, 2, 4, 4, 4, 4, 4, 4]
assert commutant_dim(Q8) == 1
# the eigenlines of qi are the two axes, and qj swaps them
assert mv(qj, (Gi(1), Gi(0))) == (Gi(0), Gi(-1)) and mv(qj, (Gi(0), Gi(1))) == (Gi(1), Gi(0))
centre = [g for g in Q8 if all(mm(g, h) == mm(h, g) for h in Q8)]
assert set(centre) == {e2, minus}
done("x.grp.extensions.representations-and-maschke.12")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.14: S3 on F_5^3, C2 on F_3^2 (instances)
# =======================================================================================
p = 5
mats = [to_mod(perm_matrix(s), p) for s in S3]
inv = [s for s in all_subspaces(p, 3) if invariant(s, mats)]
assert sorted(dim_fp(s, p) for s in inv) == [0, 1, 2, 3]
for s in inv:
    assert len(complements(s, inv, p, 3)) == 1
# C2 swapping the coordinates of F_3^2: the line of (1, 1) has the invariant complement of (1, -1)
swap3 = to_mod(perm_matrix((1, 0)), 3)
inv = [s for s in all_subspaces(3, 2) if invariant(s, [swap3])]
assert complements(span_fp([(Mod(1, 3), Mod(1, 3))], 3, 2), inv, 3, 2) == [span_fp([(Mod(1, 3), Mod(2, 3))], 3, 2)]
done("x.grp.extensions.representations-and-maschke.14 (instances only)")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.16: the group of maps x -> +-x + b of F_3^2
# =======================================================================================
def aff_mul(f, g):
    # f = (eps, b) is x -> eps x + b; (f g)(x) = f(g(x))
    return (f[0] * g[0] % 3, tuple((f[0] * y + x) % 3 for x, y in zip(f[1], g[1])))


G18 = [(eps, b) for eps in (1, 2) for b in product(range(3), repeat=2)]
ident18 = (1, (0, 0))
assert len(G18) == 18
assert all(aff_mul(aff_mul(a, b), c) == aff_mul(a, aff_mul(b, c)) for a in G18 for b in G18 for c in G18)
assert all(aff_mul(ident18, a) == a == aff_mul(a, ident18) for a in G18)
assert all(any(aff_mul(a, b) == ident18 for b in G18) for a in G18)
centre18 = [a for a in G18 if all(aff_mul(a, b) == aff_mul(b, a) for b in G18)]
assert centre18 == [ident18]
A9 = [a for a in G18 if a[0] == 1]
assert sorted(order(a, aff_mul, ident18) for a in A9) == [1] + [3] * 8          # A is not cyclic
t18 = (2, (0, 0))
assert order(t18, aff_mul, ident18) == 2
assert all(aff_mul(aff_mul(t18, a), t18) == (1, tuple(-x % 3 for x in a[1])) for a in A9)   # t a t^-1 = a^-1
assert all(aff_mul(a, (1, tuple(-x % 3 for x in a[1]))) == ident18 for a in A9)
done("x.grp.extensions.representations-and-maschke.16")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.17: F_p[G] for a p-group (instances)
# =======================================================================================
def indecomposable_instance(elts, mul, p):
    reg = regular_perms(elts, mul)
    mats = [to_mod(perm_matrix(reg[g]), p) for g in elts]
    n = len(elts)
    subs = all_subspaces(p, n)
    inv = [s for s in subs if invariant(s, mats)]
    ones = (Mod(1, p),) * n
    for s in inv:
        if 1 < len(s):
            assert ones in s                                   # every non-zero invariant subspace contains s
        if 1 < len(s) < p ** n:
            assert complements(s, inv, p, n) == []
    return len(inv)


assert indecomposable_instance(C2, pmul, 2) == 3
assert indecomposable_instance(C3, pmul, 3) == 4
indecomposable_instance(V4, pmul, 2)
indecomposable_instance(C4, pmul, 2)
done("x.grp.extensions.representations-and-maschke.17 (instances only)")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.18: a copy of S3 in GL_2(Z)
# =======================================================================================
T = mat([[0, 1], [1, 0]])
H = generate([M, T], mm)
assert len(H) == 6 and mm(mm(T, M), T) == M2
form = mat([[0, 0], [0, 0]])
for g in H:
    form = madd(form, mm(transpose(g), g))
assert all(mm(mm(transpose(g), form), g) == form for g in H)
assert form == mat([[8, -4], [-4, 8]])
# 2x^2 - 2xy + 2y^2 = x^2 + y^2 + (x - y)^2
assert all(2 * x * x - 2 * x * y + 2 * y * y == x * x + y * y + (x - y) ** 2
           for x in range(-5, 6) for y in range(-5, 6))
# the form of part (b): 2 u1 v1 - u1 v2 - u2 v1 + 2 u2 v2 is preserved by M
Sb = mat([[2, -1], [-1, 2]])
assert mm(mm(transpose(M), Sb), M) == Sb
assert mv(M, (Fr(0), Fr(1))) == (Fr(-1), Fr(-1))
done("x.grp.extensions.representations-and-maschke.18 (the instance of parts (a) and (b), and one group of order 6)")

# =======================================================================================
# x.grp.extensions.representations-and-maschke.19: the example with entries 1/2 and 2
# =======================================================================================
A = mat([[0, Fr(1, 2)], [2, 0]])
assert mm(A, A) == ident(2)
B = mat([[Fr(1, 2), 0], [0, 1]])                 # columns b1 = (1/2, 0), b2 = (0, 1)
assert mm(mm(inverse(B), A), B) == mat([[0, 1], [1, 0]])
assert mv(A, (Fr(1, 2), Fr(0))) == (Fr(0), Fr(1)) and mv(A, (Fr(0), Fr(1))) == (Fr(1, 2), Fr(0))
done("x.grp.extensions.representations-and-maschke.19 (the worked example only)")

print("all checks passed")
