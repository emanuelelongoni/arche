"""Checks of the concrete claims in 10-psl-simple.md.

Run from the cluster directory: python3 checks/psl_simple.py
Plain Python, no sympy.

Fields. F_q is modelled on the integers 0..q-1 with addition and multiplication tables. For q prime
the tables are arithmetic modulo q. The three non-prime fields are built as the cluster's conventions
say: F_4 = F_2[w]/(w^2+w+1), F_8 = F_2[t]/(t^3+t+1), F_9 = F_3[i]/(i^2+1); the element with
coefficients c_0, c_1, ... (of 1, x, x^2, ...) is numbered c_0 + c_1 p + c_2 p^2.

Matrices are tuples of rows. Groups are sets of matrices, or sets of permutations (tuples p with p[i]
the image of i; mul(p, q) is "first q, then p").

General statements (the theorems of the lesson) are tested here only on the instances listed; that
is evidence, not proof.
"""
from itertools import product
from math import gcd, factorial


def done(unit):
    print("ok", unit)


# ----------------------------------------------------------------------------------- fields
class Field:
    def __init__(self, q):
        self.q = q
        ext = {4: (2, (1, 1)), 8: (2, (1, 1, 0)), 9: (3, (1, 0))}  # x^k = -(c_0 + c_1 x + ...)
        if q in ext:
            p, low = ext[q]
            k = len(low)
            self.p = p

            def dec(a):
                return [(a // p ** j) % p for j in range(k)]

            def enc(c):
                return sum(c[j] * p ** j for j in range(k))

            def mulpoly(a, b):
                A, B = dec(a), dec(b)
                prod = [0] * (2 * k - 1)
                for i in range(k):
                    for j in range(k):
                        prod[i + j] = (prod[i + j] + A[i] * B[j]) % p
                for d in range(2 * k - 2, k - 1, -1):  # x^d = x^(d-k) * x^k = -x^(d-k) * low
                    c = prod[d]
                    prod[d] = 0
                    for j in range(k):
                        prod[d - k + j] = (prod[d - k + j] - c * low[j]) % p
                return enc(prod[:k])

            self.add = [[enc([(x + y) % p for x, y in zip(dec(a), dec(b))]) for b in range(q)]
                        for a in range(q)]
            self.mul = [[mulpoly(a, b) for b in range(q)] for a in range(q)]
        else:
            assert all(q % d for d in range(2, q)), "q must be prime or 4, 8, 9"
            self.p = q
            self.add = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        self.units = list(range(1, q))
        # field axioms that the tables must satisfy
        for a in range(q):
            assert self.add[a][0] == a and self.mul[a][1] == a
            for b in range(q):
                assert self.add[a][b] == self.add[b][a] and self.mul[a][b] == self.mul[b][a]
                for c in range(q):
                    assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
                    assert self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def from_int(self, m):
        """The image of the integer m in the field."""
        out = 0
        for _ in range(m % self.p):
            out = self.add[out][1]
        return out


FIELDS = {}


def field(q):
    if q not in FIELDS:
        FIELDS[q] = Field(q)
    return FIELDS[q]


# --------------------------------------------------------------------------------- matrices
def mmul(F, A, B):
    n = len(A)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            s = 0
            for k in range(n):
                s = F.add[s][F.mul[A[i][k]][B[k][j]]]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def mident(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def det(F, A):
    n = len(A)
    if n == 1:
        return A[0][0]
    if n == 2:
        return F.sub(F.mul[A[0][0]][A[1][1]], F.mul[A[0][1]][A[1][0]])
    total = 0
    for j in range(n):
        minor = tuple(tuple(r[k] for k in range(n) if k != j) for r in A[1:])
        term = F.mul[A[0][j]][det(F, minor)]
        total = F.add[total][term] if j % 2 == 0 else F.sub(total, term)
    return total


def all_matrices(F, n):
    rows = list(product(range(F.q), repeat=n))
    return product(rows, repeat=n)


def GL(F, n):
    return [A for A in all_matrices(F, n) if det(F, A) != 0]


def SL(F, n):
    return [A for A in all_matrices(F, n) if det(F, A) == 1]


def minv2(F, A):
    """Inverse of a 2 x 2 matrix."""
    (a, b), (c, d) = A
    di = F.inv[det(F, A)]
    return ((F.mul[d][di], F.mul[F.neg[b]][di]), (F.mul[F.neg[c]][di], F.mul[a][di]))


def E(F, n, i, j, c):
    """The elementary transvection E_ij(c), with i, j numbered from 1."""
    return tuple(tuple(c if (r, s) == (i - 1, j - 1) else (1 if r == s else 0) for s in range(n))
                 for r in range(n))


def scal(F, n, a):
    return tuple(tuple(a if i == j else 0 for j in range(n)) for i in range(n))


def is_scalar(A):
    n = len(A)
    return all(A[i][j] == 0 for i in range(n) for j in range(n) if i != j) and \
        all(A[i][i] == A[0][0] for i in range(n))


def trace(F, A):
    s = 0
    for i in range(len(A)):
        s = F.add[s][A[i][i]]
    return s


def is_transvection(F, A):
    """A != I, rank(A - I) = 1 and (A - I)^2 = 0."""
    n = len(A)
    N = tuple(tuple(F.sub(A[i][j], 1 if i == j else 0) for j in range(n)) for i in range(n))
    if all(x == 0 for r in N for x in r):
        return False
    if any(x != 0 for r in mmul(F, N, N) for x in r):
        return False
    # rank one: every 2 x 2 minor vanishes
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    if F.sub(F.mul[N[i][j]][N[k][l]], F.mul[N[i][l]][N[k][j]]) != 0:
                        return False
    return True


# ------------------------------------------------------------------- points and permutations
def points(F, n):
    """The points of P^(n-1)(F_q): the vectors whose first non-zero coordinate is 1."""
    pts = []
    for v in product(range(F.q), repeat=n):
        nz = [x for x in v if x != 0]
        if nz and nz[0] == 1:
            pts.append(v)
    return pts


def normalise(F, v):
    lead = next(x for x in v if x != 0)
    li = F.inv[lead]
    return tuple(F.mul[x][li] for x in v)


def apply(F, A, v):
    n = len(A)
    out = []
    for i in range(n):
        s = 0
        for k in range(n):
            s = F.add[s][F.mul[A[i][k]][v[k]]]
        out.append(s)
    return tuple(out)


def perm_on_points(F, A, pts, index):
    return tuple(index[normalise(F, apply(F, A, v))] for v in pts)


def perm_on_vectors(F, A, vecs, index):
    return tuple(index[apply(F, A, v)] for v in vecs)


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def porder(p):
    e = tuple(range(len(p)))
    k, x = 1, p
    while x != e:
        x = pmul(p, x)
        k += 1
    return k


def nfixed(p):
    return sum(1 for i, x in enumerate(p) if i == x)


def closure(gens, e):
    """The subgroup generated by gens, as a set; e is the identity permutation."""
    seen = {e}
    frontier = [e]
    gens = list(gens)
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = pmul(g, x)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


def conj(g, x):
    return pmul(pmul(g, x), pinv(g))


def comm(x, y):
    return pmul(pmul(x, y), pmul(pinv(x), pinv(y)))


def normal_closure(elts, ggens, e):
    """The smallest subgroup containing elts that is normalised by every element of ggens."""
    gens = [x for x in elts if x != e]
    H = closure(gens, e)
    i = 0
    while i < len(gens):
        for g in ggens:
            for gg in (g, pinv(g)):
                c = conj(gg, gens[i])
                if c not in H:
                    gens.append(c)
                    H = closure(gens, e)
        i += 1
    return frozenset(H)


def classes(G, ggens):
    """Conjugacy classes of the group G (a set), as a list of frozensets; ggens generate G."""
    left = set(G)
    out = []
    while left:
        x = next(iter(left))
        cls = {x}
        frontier = [x]
        while frontier:
            new = []
            for y in frontier:
                for g in ggens:
                    c = conj(g, y)
                    if c not in cls:
                        cls.add(c)
                        new.append(c)
            frontier = new
        out.append(frozenset(cls))
        left -= cls
    return out


def derived(ggens, e):
    return normal_closure([comm(x, y) for x in ggens for y in ggens], ggens, e)


def normal_subgroups(G, ggens, e):
    """All normal subgroups of G: the joins of normal closures of single elements."""
    cl = classes(G, ggens)
    basic = {normal_closure([next(iter(c))], ggens, e) for c in cl}
    found = set(basic)
    frontier = list(basic)
    while frontier:
        new = []
        for A in frontier:
            for B in basic:
                if B <= A:
                    continue
                J = frozenset(closure(_gens_of(A) + _gens_of(B), e))
                if J not in found:
                    found.add(J)
                    new.append(J)
        frontier = new
    return found


def _gens_of(H):
    """A generating list of the subgroup H (a frozenset), found greedily."""
    H = set(H)
    e = tuple(range(len(next(iter(H)))))
    gens, cur = [], {e}
    for x in sorted(H):
        if x not in cur:
            gens.append(x)
            cur = closure(gens, e)
            if len(cur) == len(H):
                break
    return gens


def admissible_unions(sizes, order):
    """Sums of 1 and some of the other class sizes that divide the order."""
    rest = sorted(sizes)
    assert rest[0] == 1
    rest = rest[1:]
    sums = set()
    for mask in range(1 << len(rest)):
        s = 1 + sum(rest[i] for i in range(len(rest)) if mask >> i & 1)
        if order % s == 0:
            sums.add(s)
    return sorted(sums)


# ---------------------------------------------------------------------- orders by formula
def order_gl(n, q):
    out = 1
    for i in range(n):
        out *= q ** n - q ** i
    return out


def order_sl(n, q):
    return order_gl(n, q) // (q - 1)


def order_psl(n, q):
    return order_sl(n, q) // gcd(n, q - 1)


def ndivisors(m):
    return sum(1 for d in range(1, m + 1) if m % d == 0)


# ------------------------------------------------------------------------- a linear group
class Lin:
    """SL_n(F_q) or GL_n(F_q) with its action on the points of projective space and, when asked,
    its faithful action on the non-zero vectors."""

    def __init__(self, n, q, kind="SL", on_vectors=False):
        self.F = F = field(q)
        self.n, self.q = n, q
        self.mats = SL(F, n) if kind == "SL" else GL(F, n)
        self.pts = points(F, n)
        self.pindex = {v: i for i, v in enumerate(self.pts)}
        self.e_pts = tuple(range(len(self.pts)))
        self.on_pts = {A: perm_on_points(F, A, self.pts, self.pindex) for A in self.mats}
        if on_vectors:
            self.vecs = [v for v in product(range(q), repeat=n) if any(v)]
            vindex = {v: i for i, v in enumerate(self.vecs)}
            self.e_vec = tuple(range(len(self.vecs)))
            self.on_vec = {A: perm_on_vectors(F, A, self.vecs, vindex) for A in self.mats}
        # generators: elementary transvections E_ij(c), and for GL also diag(d, 1, ..., 1)
        self.gens = [E(F, n, i, j, c) for i in range(1, n + 1) for j in range(1, n + 1) if i != j
                     for c in self._additive_generators()]
        if kind == "GL":
            for d in F.units:
                D = [list(r) for r in mident(n)]
                D[0][0] = d
                self.gens.append(tuple(tuple(r) for r in D))

    def _additive_generators(self):
        F = self.F
        return {4: [1, 2], 8: [1, 2, 4], 9: [1, 3]}.get(F.q, [1])


def check_generation(L, rep, e):
    """The stored generators generate the whole group (in the faithful representation rep)."""
    H = closure([rep[g] for g in L.gens], e)
    assert len(H) == len(set(rep.values())) and H == set(rep.values())
    return H


# =========================================================================================
# grp.linear.orders-of-simple-psl
# =========================================================================================
expected_psl2 = {4: 60, 5: 60, 7: 168, 8: 504, 9: 360, 11: 660, 13: 1092}
SLs = {}
for q in (2, 3, 4, 5, 7, 8, 9, 11, 13):
    F = field(q)
    count = sum(1 for A in all_matrices(F, 2) if det(F, A) == 1)
    assert count == order_sl(2, q) == q * (q * q - 1)
    centre = [a for a in F.units if F.mul[a][a] == 1]
    assert len(centre) == gcd(2, q - 1)
    assert count // len(centre) == order_psl(2, q)
    if q in expected_psl2:
        assert order_psl(2, q) == expected_psl2[q]
assert order_psl(2, 2) == 6 and order_psl(2, 3) == 12
for (n, q), want in {(3, 2): 168, (3, 3): 5616}.items():
    F = field(q)
    count = sum(1 for A in all_matrices(F, n) if det(F, A) == 1)
    centre = [a for a in F.units if F.mul[a][F.mul[a][a]] == 1]
    assert count == order_sl(n, q) and len(centre) == gcd(n, q - 1) and count // len(centre) == want
# PSL_3(F_4): by the formula only (the group is too large to list here)
assert order_gl(3, 4) == 63 * 60 * 48 == 181440 and order_sl(3, 4) == 60480
assert order_psl(3, 4) == 20160 == factorial(8) // 2 == order_psl(4, 2)
assert len([a for a in field(4).units if field(4).mul[a][field(4).mul[a][a]] == 1]) == 3
# all simple PSL_n(F_q) of order below 2000
def is_prime_power(m):
    for p in range(2, m + 1):
        if m % p == 0:
            while m % p == 0:
                m //= p
            return m == 1
    return False


prime_powers = [m for m in range(2, 65) if is_prime_power(m)]
assert prime_powers[:12] == [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19] and len(prime_powers) == 27
small = sorted((order_psl(n, q), n, q) for n in range(2, 9) for q in prime_powers
               if (n, q) not in ((2, 2), (2, 3)) and order_psl(n, q) < 2000)
# the bounds used in the proof
assert 125 * 124 * 24 // 3 == 124000 and 2 ** 6 * 3 * 7 * 15 == 20160
for q in prime_powers:
    if q >= 5:
        assert order_psl(3, q) >= q ** 3 * (q ** 3 - 1) * (q ** 2 - 1) // 3 >= 124000
    for n in range(4, 9):
        lower = q ** (n * (n - 1) // 2) * (q + 1)
        for i in range(3, n + 1):
            lower *= q ** i - 1
        assert order_psl(n, q) >= lower >= 20160
# n = 2: the order increases along the odd prime powers and along the powers of 2
odd = [order_psl(2, q) for q in prime_powers if q % 2 == 1]
even = [order_psl(2, q) for q in prime_powers if q % 2 == 0]
assert odd == sorted(odd) and even == sorted(even)
assert small == [(60, 2, 4), (60, 2, 5), (168, 2, 7), (168, 3, 2), (360, 2, 9), (504, 2, 8),
                 (660, 2, 11), (1092, 2, 13)]
assert order_psl(2, 16) == 4080 and order_psl(2, 17) == 2448 and order_psl(3, 3) == 5616
assert order_psl(4, 2) == 20160
done("grp.linear.orders-of-simple-psl")
done("grp.linear.orders-of-simple-psl.proof-evaluate-the-order-formula")
done("x.grp.linear.psl-simple.01")

# =========================================================================================
# The groups used below
# =========================================================================================
S = {(n, q): Lin(n, q, "SL", on_vectors=True) for (n, q) in
     ((2, 2), (2, 3), (2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (3, 2))}
G2 = {q: Lin(2, q, "GL", on_vectors=True) for q in (2, 3, 4, 5, 7)}
for L in list(S.values()) + list(G2.values()):
    check_generation(L, L.on_vec, L.e_vec)


def group_data(L):
    """Normal subgroups and derived subgroup of L in its faithful action on vectors."""
    Gs = set(L.on_vec.values())
    gg = [L.on_vec[g] for g in L.gens]
    return Gs, gg


# =========================================================================================
# grp.linear.psl-simple, statement 1: the data of the criterion for SL_n(F_q) on points
# =========================================================================================
iwasawa_table = {}
for (n, q), L in S.items():
    F = L.F
    npts = len(L.pts)
    assert npts == (q ** n - 1) // (q - 1)
    # kernel of the action on points: the scalar matrices of determinant 1
    kernel = [A for A in L.mats if L.on_pts[A] == L.e_pts]
    assert all(is_scalar(A) for A in kernel) and len(kernel) == gcd(n, q - 1)
    # 2-transitive: the stabiliser of point 0 is transitive on the other points, and G is transitive
    e1 = tuple([1] + [0] * (n - 1))
    i0 = L.pindex[e1]
    stab = [A for A in L.mats if L.on_pts[A][i0] == i0]
    assert {L.on_pts[A][i0] for A in L.mats} == set(range(npts))
    other = next(i for i in range(npts) if i != i0)
    assert {L.on_pts[A][other] for A in stab} == set(range(npts)) - {i0}
    assert len(stab) * npts == len(L.mats)
    # Q: first row (1, u), rest the identity
    Q = [A for A in L.mats
         if A[0][0] == 1 and all(A[i][j] == (1 if i == j else 0) for i in range(1, n) for j in range(n))]
    assert len(Q) == q ** (n - 1) and set(Q) <= set(stab)
    assert all(mmul(F, A, B) == mmul(F, B, A) for A in Q for B in Q)               # abelian
    Qv = {L.on_vec[A] for A in Q}
    assert all(conj(L.on_vec[h], x) in Qv for h in stab for x in Qv)               # normal in the stabiliser
    assert all(A == mident(n) or is_transvection(F, A) for A in Q)
    # the conjugates of Q in SL_n: one for each point; their union is I and all transvections
    conjugates = {frozenset(conj(L.on_vec[g], x) for x in Qv) for g in L.mats}
    assert len(conjugates) == npts
    union = set().union(*conjugates)
    transv = {L.on_vec[A] for A in L.mats if is_transvection(F, A)}
    assert union == transv | {L.e_vec}
    assert len(transv) == (q ** n - 1) * (q ** (n - 1) - 1) // (q - 1) == npts * (q ** (n - 1) - 1)
    assert len(closure(list(union), L.e_vec)) == len(L.mats)                      # they generate SL_n
    Gs, gg = group_data(L)
    D = derived(gg, L.e_vec)
    perfect = len(D) == len(Gs)
    assert perfect == ((n, q) not in ((2, 2), (2, 3)))
    # conclusion 1 of the criterion: every normal subgroup lies in the kernel or contains G'
    Kv = frozenset(L.on_vec[A] for A in kernel)
    normals = normal_subgroups(Gs, gg, L.e_vec)
    assert all(N <= Kv or D <= N for N in normals)
    iwasawa_table[(n, q)] = dict(order=len(L.mats), points=npts, kernel=len(kernel), stab=len(stab),
                                 Q=len(Q), transvections=len(transv), derived=len(D),
                                 normal_orders=sorted(len(N) for N in normals))
    if perfect:
        # statement 3: PSL_n(F_q) is simple; statement 1 of normal-subgroups-of-sl-and-gl
        assert all(N <= Kv or len(N) == len(Gs) for N in normals)
        assert len(normals) == ndivisors(gcd(n, q - 1)) + 1

assert iwasawa_table[(2, 2)]["normal_orders"] == [1, 3, 6] and iwasawa_table[(2, 2)]["derived"] == 3
assert iwasawa_table[(2, 3)]["normal_orders"] == [1, 2, 8, 24] and iwasawa_table[(2, 3)]["derived"] == 8
assert iwasawa_table[(2, 4)] == dict(order=60, points=5, kernel=1, stab=12, Q=4, transvections=15,
                                     derived=60, normal_orders=[1, 60])
assert iwasawa_table[(2, 5)] == dict(order=120, points=6, kernel=2, stab=20, Q=5, transvections=24,
                                     derived=120, normal_orders=[1, 2, 120])
assert iwasawa_table[(3, 2)] == dict(order=168, points=7, kernel=1, stab=24, Q=4, transvections=21,
                                     derived=168, normal_orders=[1, 168])
assert iwasawa_table[(2, 7)]["normal_orders"] == [1, 2, 336]
assert iwasawa_table[(2, 8)]["normal_orders"] == [1, 504]
assert iwasawa_table[(2, 9)]["normal_orders"] == [1, 2, 720]
assert iwasawa_table[(2, 3)]["stab"] == 6 and iwasawa_table[(2, 3)]["Q"] == 3
assert iwasawa_table[(2, 3)]["transvections"] == 8 and iwasawa_table[(2, 3)]["points"] == 4
assert iwasawa_table[(2, 2)]["stab"] == 2 and iwasawa_table[(2, 2)]["Q"] == 2
assert iwasawa_table[(2, 2)]["transvections"] == 3 and iwasawa_table[(2, 2)]["points"] == 3
done("grp.linear.psl-simple (the criterion's data and its conclusion for SL_2(F_q), q = 2, 3, 4, 5, 7, 8, 9, and SL_3(F_2))")
done("grp.linear.eg-criterion-on-three-small-groups")
done("grp.linear.eg-where-the-proofs-stop-for-f2-and-f3 (criterion)")
done("grp.linear.false-psl-always-simple")

# the commutator identity behind perfectness, and its failure over F_2 and F_3
for q in (2, 3, 4, 5, 7, 8, 9):
    F = field(q)
    for a in F.units:
        ai = F.inv[a]
        d = ((a, 0), (0, ai))
        for b in range(q):
            x = E(F, 2, 1, 2, b)
            c = mmul(F, mmul(F, d, x), mmul(F, minv2(F, d), minv2(F, x)))
            assert c == E(F, 2, 1, 2, F.mul[F.sub(F.mul[a][a], 1)][b])
    has = any(F.mul[a][a] != 1 for a in F.units)
    assert has == (q > 3)
done("grp.linear.eg-where-the-proofs-stop-for-f2-and-f3 (no a with a^2 != 1)")


# =========================================================================================
# grp.linear.psl-simple.proof-a-normal-subgroup-of-sl2-contains-a-transvection
# The recipe of Proof B, run literally on every non-central g of SL_2(F_q).
# =========================================================================================
def proof_b_recipe(F, g):
    """Returns a list of matrices E_12(z) with z != 0, each built from g by the steps of Proof B
    (conjugates of g and of g^-1 by matrices of determinant 1, and their products).
    Every intermediate claim of the proof is asserted."""
    q = F.q
    I2 = mident(2)
    assert det(F, g) == 1 and not is_scalar(g)
    # Step 1: a vector v with v, gv independent; h = (v | c gv) with det h = 1
    v = next(v for v in product(range(q), repeat=2)
             if any(v) and det(F, ((v[0], apply(F, g, v)[0]), (v[1], apply(F, g, v)[1]))) != 0)
    gv = apply(F, g, v)
    c = F.inv[det(F, ((v[0], gv[0]), (v[1], gv[1])))]
    h = ((v[0], F.mul[c][gv[0]]), (v[1], F.mul[c][gv[1]]))
    assert det(F, h) == 1
    g1 = mmul(F, mmul(F, minv2(F, h), g), h)
    t = trace(F, g)
    ci = F.inv[c]
    assert g1 == ((0, F.neg[c]), (ci, t))
    out = []
    fourth = [a for a in F.units if F.mul[F.mul[a][a]][F.mul[a][a]] != 1]
    if fourth:
        # Step 2: u = g1^-1 (d g1 d^-1), upper triangular with diagonal a^-2, a^2
        a = fourth[0]
        ai = F.inv[a]
        d = ((a, 0), (0, ai))
        u = mmul(F, minv2(F, g1), mmul(F, mmul(F, d, g1), minv2(F, d)))
        a2 = F.mul[a][a]
        assert u == ((F.inv[a2], F.mul[F.mul[t][c]][F.sub(1, a2)]), (0, a2))
        # Step 3: [u, E_12(y)] = E_12((a^-4 - 1) y)
        coeff = F.sub(F.inv[F.mul[a2][a2]], 1)
        assert coeff != 0
        for y in F.units:
            x = E(F, 2, 1, 2, y)
            k = mmul(F, mmul(F, u, x), mmul(F, minv2(F, u), minv2(F, x)))
            assert k == E(F, 2, 1, 2, F.mul[coeff][y])
            out.append(k)
        assert {k[0][1] for k in out} == set(F.units)
        return out
    assert q == 5
    if t == 0:
        # the detour: m = [g1, E_12(c)] has trace 3
        x = E(F, 2, 1, 2, c)
        m = mmul(F, mmul(F, g1, x), mmul(F, minv2(F, g1), minv2(F, x)))
        assert m == ((1, F.neg[c]), (F.neg[ci], 2)) and trace(F, m) == 3 and not is_scalar(m)
        return proof_b_recipe(F, m)
    a = 2
    d = ((2, 0), (0, 3))
    u = mmul(F, minv2(F, g1), mmul(F, mmul(F, d, g1), minv2(F, d)))
    tc = F.mul[t][c]
    assert u == ((4, F.mul[2][tc]), (0, 4))
    u2 = mmul(F, u, u)
    assert u2 == E(F, 2, 1, 2, tc) and tc != 0
    k = I2
    for _ in range(4):
        k = mmul(F, k, u2)
        out.append(k)
    assert {k[0][1] for k in out} == set(F.units) and all(k == E(F, 2, 1, 2, k[0][1]) for k in out)
    return out


for q in (4, 5, 7, 8, 9, 11, 13):
    F = field(q)
    for g in SL(F, 2):
        if not is_scalar(g):
            proof_b_recipe(F, g)
    # the last step: w E_12(z) w^-1 = E_21(-z)
    w = ((0, F.neg[1]), (1, 0))
    for z in range(q):
        assert mmul(F, mmul(F, w, E(F, 2, 1, 2, z)), minv2(F, w)) == E(F, 2, 2, 1, F.neg[z])
# where the recipe stops: over F_2, F_3, F_5 every a has a^4 = 1; over F_2 and F_3 also a^2 = 1
for q in (2, 3, 5):
    F = field(q)
    assert all(F.mul[F.mul[a][a]][F.mul[a][a]] == 1 for a in F.units)
    assert all(F.mul[a][a] == 1 for a in F.units) == (q in (2, 3))
done("grp.linear.psl-simple.proof-a-normal-subgroup-of-sl2-contains-a-transvection (recipe on all non-central g, q = 4, 5, 7, 8, 9, 11, 13)")
done("grp.linear.eg-where-the-proofs-stop-for-f2-and-f3 (direct proof)")


# =========================================================================================
# PSL_2(F_q) as a group of permutations of the projective line
# =========================================================================================
def psl2(q):
    L = S[(2, q)] if (2, q) in S else Lin(2, q, "SL")
    Gp = set(L.on_pts.values())
    gg = [L.on_pts[g] for g in L.gens]
    assert len(Gp) == order_psl(2, q)
    return L, Gp, gg


def class_table(Gp, gg):
    """Sorted list of (class size, element order, number of fixed points)."""
    out = []
    for c in classes(Gp, gg):
        x = next(iter(c))
        assert len({(porder(y), nfixed(y)) for y in c}) == 1
        out.append((len(c), porder(x), nfixed(x)))
    return sorted(out)


def centraliser(Gp, x):
    return [y for y in Gp if pmul(x, y) == pmul(y, x)]


# ---- the pair, and Proof C
L3, P3, gg3 = psl2(3)
assert len(P3) == 12
t3 = class_table(P3, gg3)
assert sorted(s for s, _, _ in t3) == [1, 3, 4, 4]
assert admissible_unions([s for s, _, _ in t3], 12) == [1, 4, 12]
# the normal subgroup of order 4: the identity and the three elements of order 2, images of trace 0
F = field(3)
V3 = {L3.on_pts[A] for A in L3.mats if trace(F, A) == 0} | {L3.e_pts}
assert len(V3) == 4 and all(porder(x) in (1, 2) for x in V3)
assert V3 == closure(list(V3), L3.e_pts) and all(conj(g, x) in V3 for g in P3 for x in V3)
assert sorted(len(N) for N in normal_subgroups(P3, gg3, L3.e_pts)) == [1, 4, 12]
# the three involutions as Moebius maps on (oo, 0, 1, 2): z -> -1/z, z -> (z+1)/(z-1), z -> (1-z)/(1+z)
for A in (((0, 2), (1, 0)), ((1, 1), (1, 2)), ((2, 1), (1, 1))):
    assert det(F, A) == 1 and trace(F, A) == 0 and L3.on_pts[A] in V3 and nfixed(L3.on_pts[A]) == 0
# the eight matrices of trace 0 and I, -I form the quaternion subgroup, the derived subgroup of SL_2(F_3)
Gs, gg = group_data(S[(2, 3)])
Q8 = frozenset(S[(2, 3)].on_vec[A] for A in S[(2, 3)].mats if trace(F, A) == 0 or is_scalar(A))
assert len(Q8) == 8 and derived(gg, S[(2, 3)].e_vec) == Q8

L5, P5, gg5 = psl2(5)
t5 = class_table(P5, gg5)
assert t5 == [(1, 1, 6), (12, 5, 1), (12, 5, 1), (15, 2, 2), (20, 3, 0)]
assert admissible_unions([s for s, _, _ in t5], 60) == [1, 60]
assert sorted(len(N) for N in normal_subgroups(P5, gg5, L5.e_pts)) == [1, 60]
# the steps of Proof C for q = 5
F = field(5)
by_fixed = {k: [x for x in P5 if nfixed(x) == k] for k in (0, 1, 2, 6)}
assert [len(by_fixed[k]) for k in (6, 1, 2, 0)] == [1, 24, 15, 20]
assert sum(len(v) for v in by_fixed.values()) == 60                    # no element fixes 3, 4 or 5 points
assert {porder(x) for x in by_fixed[1]} == {5} and {porder(x) for x in by_fixed[2]} == {2}
assert {porder(x) for x in by_fixed[0]} == {3}
assert {len(centraliser(P5, x)) for x in by_fixed[1]} == {5}
assert {len(centraliser(P5, x)) for x in by_fixed[2]} == {4}
assert {len(centraliser(P5, x)) for x in by_fixed[0]} == {3}
# elements without fixed points are those of trace 1 or -1, and A^3 = -tI for them
for A in L5.mats:
    t = trace(F, A)
    if nfixed(L5.on_pts[A]) == 0:
        assert t in (1, 4)
        assert mmul(F, A, mmul(F, A, A)) == scal(F, 2, F.neg[t])
    else:
        assert t not in (1, 4)
# stabiliser of oo in PSL_2(F_5): z -> az + b with a in {1, 4}; only z -> z + b (b != 0) fix nothing else
ioo = L5.pindex[(1, 0)]
stab_oo = {x for x in P5 if x[ioo] == ioo}
assert len(stab_oo) == 10 and sum(1 for x in stab_oo if nfixed(x) == 1) == 4
# the centraliser of z -> -z is {z, -z, 1/z, -1/z}
mz = L5.on_pts[((2, 0), (0, 3))]
four = {L5.e_pts, mz, L5.on_pts[((0, 2), (2, 0))], L5.on_pts[((0, 1), (4, 0))]}
assert set(centraliser(P5, mz)) == four and nfixed(mz) == 2
done("grp.linear.pair-psl2-f3-and-psl2-f5")

L7, P7, gg7 = psl2(7)
t7 = class_table(P7, gg7)
assert sorted(s for s, _, _ in t7) == [1, 21, 24, 24, 42, 56]
assert t7 == [(1, 1, 8), (21, 2, 0), (24, 7, 1), (24, 7, 1), (42, 4, 0), (56, 3, 2)]
assert admissible_unions([s for s, _, _ in t7], 168) == [1, 168]
assert sorted(len(N) for N in normal_subgroups(P7, gg7, L7.e_pts)) == [1, 168]
done("grp.linear.psl-simple.proof-class-sizes-have-no-admissible-union")

# ---- class sizes of the other small cases (example, and Exercises on F_4 and F_8)
L4, P4, gg4 = psl2(4)
t4 = class_table(P4, gg4)
assert t4 == [(1, 1, 5), (12, 5, 0), (12, 5, 0), (15, 2, 1), (20, 3, 2)]
assert admissible_unions([s for s, _, _ in t4], 60) == [1, 60]
L8, P8, gg8 = psl2(8)
t8 = class_table(P8, gg8)
assert sorted(s for s, _, _ in t8) == [1, 56, 56, 56, 56, 63, 72, 72, 72]
assert admissible_unions([s for s, _, _ in t8], 504) == [1, 504]
assert sorted((s, o) for s, o, _ in t8) == [(1, 1), (56, 3), (56, 9), (56, 9), (56, 9), (63, 2),
                                            (72, 7), (72, 7), (72, 7)]
L9, P9, gg9 = psl2(9)
t9 = class_table(P9, gg9)
assert sorted(s for s, _, _ in t9) == [1, 40, 40, 45, 72, 72, 90]
assert admissible_unions([s for s, _, _ in t9], 360) == [1, 360]
done("grp.linear.eg-class-sizes-of-small-psl2")
print("class tables (size, order, fixed points):", {3: t3, 4: t4, 5: t5, 7: t7, 8: t8, 9: t9})

# =========================================================================================
# grp.linear.normal-subgroups-of-sl-and-gl
# =========================================================================================
gl_normals = {}
for q, L in G2.items():
    F = L.F
    Gs, gg = group_data(L)
    normals = normal_subgroups(Gs, gg, L.e_vec)
    SLv = frozenset(L.on_vec[A] for A in L.mats if det(F, A) == 1)
    Zv = frozenset(L.on_vec[A] for A in L.mats if is_scalar(A))
    gl_normals[q] = sorted(len(N) for N in normals)
    good = all(N <= Zv or SLv <= N for N in normals)
    assert good == (q not in (2, 3))
    if q not in (2, 3):
        assert len(normals) == 2 * ndivisors(q - 1)
        # the two families: subgroups of the scalars, and det^-1(D)
        central = sorted(len(N) for N in normals if N <= Zv)
        above = sorted(len(N) // len(SLv) for N in normals if SLv <= N)
        divs = [d for d in range(1, q) if (q - 1) % d == 0]
        assert central == divs and above == divs
        # (*): the normal closure of any single non-scalar matrix contains SL_2
        cl = classes(Gs, gg)
        for c in cl:
            x = next(iter(c))
            if x not in Zv:
                assert SLv <= normal_closure([x], gg, L.e_vec)
assert gl_normals[5] == [1, 2, 4, 120, 240, 480]
assert gl_normals[7] == [1, 2, 3, 6, 336, 672, 1008, 2016]
assert gl_normals[4] == [1, 3, 60, 180]
assert gl_normals[3] == [1, 2, 8, 24, 48] and gl_normals[2] == [1, 3, 6]
# GL_3(F_2) = SL_3(F_2): two normal subgroups
assert iwasawa_table[(3, 2)]["normal_orders"] == [1, 168] and 2 * ndivisors(1) == 2
done("grp.linear.normal-subgroups-of-sl-and-gl (SL_2(F_q), q = 4, 5, 7, 8, 9; SL_3(F_2); GL_2(F_q), q = 4, 5, 7)")
done("grp.linear.eg-normal-subgroups-of-gl2-f5")
done("grp.linear.false-normal-subgroups-of-gl-in-exceptional-case")
# GL_2(F_9), for Exercise 2: eight normal subgroups
L9 = Lin(2, 9, "GL", on_vectors=True)
check_generation(L9, L9.on_vec, L9.e_vec)
Gs9, gg9 = group_data(L9)
assert len(Gs9) == 5760
assert sorted(len(N) for N in normal_subgroups(Gs9, gg9, L9.e_vec)) == [1, 2, 4, 8, 720, 1440, 2880, 5760]
assert 2 * ndivisors(8) == 8 and 2 * ndivisors(3) == 4 and ndivisors(gcd(3, 3)) == 2
done("x.grp.linear.psl-simple.02")
# false-lifting-without-perfect: GL_2(F_4) = SL_2(F_4) x Z, and PGL_2(F_4) is simple
L = G2[4]
Gs, gg = group_data(L)
SLv = frozenset(L.on_vec[A] for A in L.mats if det(L.F, A) == 1)
Zv = frozenset(L.on_vec[A] for A in L.mats if is_scalar(A))
assert len(Gs) == 180 and len(Zv) == 3 and len(SLv) == 60 and len(SLv & Zv) == 1
assert len({pmul(a, b) for a in SLv for b in Zv}) == 180
assert set(derived(gg, L.e_vec)) == set(SLv)
Gp = set(L.on_pts.values())
assert len(Gp) == 60 and sorted(len(N) for N in normal_subgroups(Gp, [L.on_pts[g] for g in L.gens], L.e_pts)) == [1, 60]
done("grp.linear.false-lifting-without-perfect")
# Exercise 3: SL_n(F_q) simple iff gcd(n, q - 1) = 1, on the cases built
for (n, q), row in iwasawa_table.items():
    if (n, q) not in ((2, 2), (2, 3)):
        assert (row["normal_orders"] == [1, order_sl(n, q)]) == (gcd(n, q - 1) == 1)
assert iwasawa_table[(2, 2)]["normal_orders"] != [1, 6] and gcd(2, 1) == 1
done("x.grp.linear.psl-simple.03")

# PGL_2(F_q): its normal subgroups are 1 and those containing the image of SL_2
for q in (4, 5, 7):
    L = G2[q]
    F = L.F
    Gp = set(L.on_pts.values())
    gg = [L.on_pts[g] for g in L.gens]
    assert len(Gp) == order_sl(2, q)
    img = frozenset(L.on_pts[A] for A in L.mats if det(F, A) == 1)
    assert len(Gp) // len(img) == gcd(2, q - 1)
    normals = normal_subgroups(Gp, gg, L.e_pts)
    assert all(len(N) == 1 or img <= N for N in normals)
    assert sorted(len(N) for N in normals) == ([1, len(Gp)] if q == 4 else [1, len(Gp) // 2, len(Gp)])
done("grp.linear.false-pgl-simple")

# =========================================================================================
# grp.linear.exceptional-cases-solvable
# =========================================================================================
# PGL_2(F_2) on 3 points: all 6 permutations. PGL_2(F_3) on 4 points: all 24; the image of SL_2(F_3)
# is the group of even permutations.
def is_even(p):
    seen, parity = set(), 0
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            parity += length - 1
    return parity % 2 == 0


L = G2[2]
assert len(set(L.on_pts.values())) == 6 == factorial(3) and len(L.pts) == 3
L = G2[3]
F = L.F
assert len(set(L.on_pts.values())) == 24 == factorial(4) and len(L.pts) == 4
img = {L.on_pts[A] for A in L.mats if det(F, A) == 1}
assert len(img) == 12 and all(is_even(p) for p in img)
assert [A for A in L.mats if L.on_pts[A] == L.e_pts] == [scal(F, 2, 1), scal(F, 2, 2)] or \
    sorted(A for A in L.mats if L.on_pts[A] == L.e_pts) == sorted([scal(F, 2, 1), scal(F, 2, 2)])
# derived series of GL_2(F_3): 48, 24, 8, 2, 1
Gs, gg = group_data(L)
series = [len(Gs)]
H = frozenset(Gs)
Hg = gg
while True:
    D = derived(Hg, L.e_vec)
    if len(D) == len(H):
        break
    series.append(len(D))
    H, Hg = D, _gens_of(D)
    if len(D) == 1:
        break
assert series == [48, 24, 8, 2, 1]
# derived series of SL_2(F_2) = GL_2(F_2): 6, 3, 1
L = G2[2]
Gs, gg = group_data(L)
D = derived(gg, L.e_vec)
assert len(D) == 3 and len(derived(_gens_of(D), L.e_vec)) == 1
# non-exceptional: the derived series of GL_2(F_q) stops at SL_2(F_q), q = 4, 5, 7
for q in (4, 5, 7):
    L = G2[q]
    Gs, gg = group_data(L)
    D = derived(gg, L.e_vec)
    assert len(D) == order_sl(2, q) and len(derived(_gens_of(D), L.e_vec)) == len(D)
done("grp.linear.exceptional-cases-solvable")
done("grp.linear.exceptional-cases-solvable.proof-identify-by-the-action-on-the-line")
done("x.grp.linear.psl-simple.11")

# =========================================================================================
# false statements
# =========================================================================================
# SL_2(F_5): perfect, centre of order 2, not simple. SL_2(F_4) and SL_3(F_2): trivial centre, simple.
assert iwasawa_table[(2, 5)]["derived"] == 120 and iwasawa_table[(2, 5)]["kernel"] == 2
assert iwasawa_table[(2, 4)]["kernel"] == 1 and iwasawa_table[(3, 2)]["kernel"] == 1
for n in range(2, 7):
    for q in (2, 3, 4, 5, 7, 8, 9):
        simple = gcd(n, q - 1) == 1 and (n, q) not in ((2, 2), (2, 3))
        assert simple == (order_sl(n, q) == order_psl(n, q) and (n, q) not in ((2, 2), (2, 3)))
done("grp.linear.false-sl-simple")
done("grp.linear.false-perfect-implies-simple")

# PSL_2(Z): reduction modulo 2
F = field(2)
red = closure([S[(2, 2)].on_vec[E(F, 2, 1, 2, 1)], S[(2, 2)].on_vec[E(F, 2, 2, 1, 1)]], S[(2, 2)].e_vec)
assert len(red) == 6                                     # E_12(1), E_21(1) map onto SL_2(F_2)
A = ((1, 2), (0, 1))                                     # E_12(2): in the kernel, not I or -I
assert all((A[i][j] - (1 if i == j else 0)) % 2 == 0 for i in range(2) for j in range(2))
assert A != ((1, 0), (0, 1)) and A != ((-1, 0), (0, -1))
# the action on P^1(Q) is not primitive: reduction mod 2 of primitive vectors is compatible with SL_2(Z)
def intmul(X, v):
    return (X[0][0] * v[0] + X[0][1] * v[1], X[1][0] * v[0] + X[1][1] * v[1])


prim = [(a, c) for a in range(-6, 7) for c in range(-6, 7) if gcd(a, c) == 1]
for X in (((1, 1), (0, 1)), ((1, 0), (1, 1)), ((2, 1), (1, 1)), ((3, 5), (1, 2))):
    assert X[0][0] * X[1][1] - X[0][1] * X[1][0] == 1
    for v in prim:
        w_ = intmul(X, v)
        assert gcd(w_[0], w_[1]) == 1
        red_v = (v[0] % 2, v[1] % 2)
        assert (w_[0] % 2, w_[1] % 2) == (
            (X[0][0] * red_v[0] + X[0][1] * red_v[1]) % 2, (X[1][0] * red_v[0] + X[1][1] * red_v[1]) % 2)
assert {(v[0] % 2, v[1] % 2) for v in prim} == {(1, 0), (0, 1), (1, 1)}
# sizes of SL_2(Z/m)
def sl2_mod(m):
    return sum(1 for a in range(m) for b in range(m) for c in range(m) for d in range(m)
               if (a * d - b * c) % m == 1)


assert [sl2_mod(m) for m in (2, 3, 4, 5, 6, 7)] == [6, 24, 48, 120, 144, 336]
assert all(sl2_mod(p) == p * (p * p - 1) for p in (2, 3, 5, 7, 11))
done("grp.linear.false-psl2-z-simple")
done("x.grp.linear.psl-simple.16")

# composition factors of GL_2(F_7): indices 6 = 2 * 3, 168, 2
assert order_gl(2, 7) == 2016 and order_sl(2, 7) == 336 and order_psl(2, 7) == 168
assert 2016 // 336 == 6 and 336 // 168 == 2 and 2 * 3 * 168 * 2 == 2016
assert order_gl(2, 3) == 48 == 2 * 3 * 2 * 2 * 2
assert order_gl(3, 4) == 3 * 20160 * 3 and order_gl(2, 9) == 5760 == 8 * 360 * 2
assert order_gl(2, 5) == 480 == 4 * 60 * 2 and order_gl(2, 4) == 180 == 3 * 60
done("grp.linear.eg-composition-factors-of-gl2-f7")
done("x.grp.linear.psl-simple.12")

# =========================================================================================
# remaining exercises
# =========================================================================================
# Exercise 5: over F_3 the element a = 2 has a^2 - 1 = 0, so the commutator identity gives only I
F = field(3)
assert F.sub(F.mul[2][2], 1) == 0 and F.from_int(3) == 0
assert iwasawa_table[(2, 3)]["derived"] == 8 != 24
done("x.grp.linear.psl-simple.05")

# Exercise 7: transvections in the normal closure of diag(2, 4) and of w in SL_2(F_7)
F = field(7)
I2 = mident(2)


def cj(F, h, x):
    return mmul(F, mmul(F, h, x), minv2(F, h))


g = ((2, 0), (0, 4))
assert det(F, g) == 1 and not is_scalar(g)
x5 = E(F, 2, 1, 2, 5)
assert mmul(F, g, cj(F, x5, minv2(F, g))) == E(F, 2, 1, 2, 1)          # g . (x g^-1 x^-1) = E_12(1)
assert mmul(F, mmul(F, g, x5), mmul(F, minv2(F, g), minv2(F, x5))) == E(F, 2, 1, 2, 1)
w = ((0, 6), (1, 0))
wi = minv2(F, w)
d = ((3, 0), (0, 5))
assert det(F, d) == 1 and F.mul[3][3] == 2 and F.mul[2][2] == 4
u = mmul(F, wi, cj(F, d, w))
assert u == ((4, 0), (0, 2))
x1 = E(F, 2, 1, 2, 1)
assert mmul(F, mmul(F, u, x1), mmul(F, minv2(F, u), minv2(F, x1))) == x1   # [u, E_12(1)] = E_12(1)
four_conjugates = [wi, cj(F, d, w), cj(F, mmul(F, x1, d), wi), cj(F, x1, w)]
prod4 = I2
for m_ in four_conjugates:
    prod4 = mmul(F, prod4, m_)
assert prod4 == x1
assert F.sub(F.inv[F.mul[2][2]], 1) == 1                               # a^-4 - 1 = 1 for a = 3
done("x.grp.linear.psl-simple.07")

# Exercise 8: the arithmetic of the index bounds
assert factorial(4) // 2 < 60 and (factorial(5) // 2) % 60 == 0
assert all((factorial(m) // 2) % 168 != 0 for m in range(2, 7)) and (factorial(7) // 2) % 168 == 0
assert all((factorial(m) // 2) % 336 != 0 for m in range(2, 7))
done("x.grp.linear.psl-simple.08")

# Exercise 9: one element of order 2 in SL_2(F_q) for q odd; none besides I for q even
for q in (3, 5, 7, 9, 11, 13):
    F = field(q)
    invs = [A for A in SL(F, 2) if A != mident(2) and mmul(F, A, A) == mident(2)]
    assert invs == [scal(F, 2, F.neg[1])]
    assert (q * (q * q - 1) // 2) % 4 == 0
done("x.grp.linear.psl-simple.09")

# Exercise 10: SL_2(F_5) is perfect of order 120 and not simple
assert iwasawa_table[(2, 5)]["order"] == 120 and iwasawa_table[(2, 5)]["derived"] == 120
assert iwasawa_table[(2, 5)]["normal_orders"] == [1, 2, 120]
done("x.grp.linear.psl-simple.10")

# Exercise 13: PSL_2(F_8) from its class sizes
sizes8 = sorted(s for s, _, _ in t8)
assert sizes8 == [1, 56, 56, 56, 56, 63, 72, 72, 72] and sum(sizes8) == 504 == 8 * 63
sols = [(a, b, c) for a in (0, 1) for b in range(4) for c in range(5)
        if 504 % (1 + 63 * a + 72 * b + 56 * c) == 0]
assert sols == [(0, 0, 0), (1, 3, 4)]
assert [d_ for d_ in (1, 3, 7, 9, 21, 63) if d_ % 8 == 1] == [1, 9]
assert not any(9 * b + 7 * c == 1 for b in range(4) for c in range(5))
assert [(b, c) for b in range(4) for c in range(5) if 8 + 9 * b + 7 * c in (9, 21, 63)] == [(3, 4)]
done("x.grp.linear.psl-simple.13")

# Exercise 15: centres of SL_2(F_5), SL_3(F_4), SL_4(F_5)
def nth_roots_of_one(F, n):
    out = []
    for a in F.units:
        x = 1
        for _ in range(n):
            x = F.mul[x][a]
        if x == 1:
            out.append(a)
    return out


assert len(nth_roots_of_one(field(5), 2)) == 2 and len(nth_roots_of_one(field(4), 3)) == 3
assert len(nth_roots_of_one(field(5), 4)) == 4
assert order_sl(2, 5) == 120 and order_sl(3, 4) == 60480 and order_sl(4, 5) == 7254000000 * 4
assert order_psl(4, 5) == 7254000000
done("x.grp.linear.psl-simple.15")

# Exercise 17: PSL_2(F_7) without the classes of fixed-point-free elements
F = field(7)
one_fixed = [x for x in P7 if nfixed(x) == 1]
two_fixed = [x for x in P7 if nfixed(x) == 2]
assert len(one_fixed) == 48 and {porder(x) for x in one_fixed} == {7}
assert len(two_fixed) == 56 and {porder(x) for x in two_fixed} == {3}
assert {nfixed(x) for x in P7} == {0, 1, 2, 8}
assert {x for x in P7 if porder(x) == 7} == set(one_fixed) and {x for x in P7 if porder(x) == 3} == set(two_fixed)
assert all(nfixed(x) == 0 for x in P7 if porder(x) in (2, 4, 8))
ioo7 = L7.pindex[(1, 0)]
assert sum(1 for x in P7 if x[ioo7] == ioo7) == 21
y = L7.on_pts[((3, 0), (0, 5))]                                         # z -> 3z/5 = 2z
i0, i1, i2 = (L7.pindex[normalise(F, (z_, 1))] for z_ in (0, 1, 2))   # the points 0, 1, 2
assert y[i1] == i2 and y[ioo7] == ioo7 and y[i0] == i0 and porder(y) == 3
k = L7.on_pts[((0, 6), (1, 0))]                                         # z -> -1/z
assert conj(k, y) == pinv(y) == pmul(y, y)
swappers = [x for x in P7 if x[i0] == ioo7 and x[ioo7] == i0]
assert swappers and not any(pmul(x, y) == pmul(y, x) for x in swappers)
assert (F.mul[4][1] != 1) and F.inv[2] == 4
assert 8 not in [len(N) for N in normal_subgroups(P7, gg7, L7.e_pts)]
assert [n_ for n_ in (7, 14, 28, 56) if n_ >= 49] == [56]
assert [n_ for n_ in (3, 6, 12, 24) if n_ >= 57] == []
done("x.grp.linear.psl-simple.17")

# Exercise 19: SL_2(F_4) acts faithfully on 5 points by even permutations
assert len(P4) == 60 and len(L4.pts) == 5 and all(is_even(p) for p in P4)
assert len(L4.mats) == 60
done("x.grp.linear.psl-simple.19")

# Exercise 20: degrees of faithful permutation actions of PSL_2(F_q), q = 5, 7, 9, 11
def least_m(order):
    m = 1
    while (factorial(m) // 2) % order != 0 or factorial(m) < 2:
        m += 1
    return m


assert [least_m(order_psl(2, q)) for q in (5, 7, 9, 11)] == [5, 7, 6, 11]
assert least_m(order_psl(2, 4)) == 5 and least_m(order_psl(2, 8)) == 7 and least_m(order_psl(2, 13)) == 13
# explicit subgroups of index 5, 7, 6, 11 (matrices of determinant 1, read as Moebius maps)
subgroup_gens = {
    5: (((0, 1), (4, 0)), ((1, 1), (2, 3)), 12),     # z -> -1/z, z -> (z+1)/(2z+3)
    7: (((0, 1), (6, 0)), ((1, 4), (1, 5)), 24),     # z -> -1/z, z -> (z+4)/(z+5)
    9: (((0, 1), (2, 0)), ((1, 4), (0, 1)), 60),     # z -> -1/z, z -> z + (1+i)
    11: (((0, 1), (10, 0)), ((0, 2), (5, 1)), 60),   # z -> -1/z, z -> 2/(5z+1)
}
for q, (A1, A2, size) in subgroup_gens.items():
    L = S[(2, q)] if (2, q) in S else Lin(2, q, "SL")
    F = L.F
    assert det(F, A1) == 1 and det(F, A2) == 1
    p1, p2 = L.on_pts[A1], L.on_pts[A2]
    assert porder(p1) == 2 and porder(p2) == 3
    H = closure([p1, p2], L.e_pts)
    assert len(H) == size and order_psl(2, q) // size == {5: 5, 7: 7, 9: 6, 11: 11}[q]
    assert order_psl(2, q) // size < q + 1
assert field(9).add[1][3] == 4                                          # the element 1 + i of F_9 is number 4
done("x.grp.linear.psl-simple.20")
