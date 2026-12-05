"""Checks of the concrete claims in 09-supersolvable-groups.md.

Run from anywhere: python3 lessons/groups/solvable/checks/supersolvable_groups.py

Plain Python, brute force. A finite group is given by a list of elements and a multiplication
`mul(x, y)` meaning "x after y" (permutations compose right to left, as in the lesson). The
elements are replaced by their indices in a multiplication table. Permutations are tuples p with
p[i] the image of i; points are numbered from 0 here and from 1 in the lesson. Matrices over F_p
are tuples of rows; affine maps are pairs (matrix or scalar, translation).

Supersolvability is tested straight from the definition, with no theorem of the lesson used:
G is supersolvable when some chain 1 = N_0 < N_1 < ... < N_k = G of normal subgroups of G has
every N_{i+1}/N_i cyclic. The test finds every normal subgroup of G (all products of normal
closures of single elements) and searches the chains upward from 1. A quotient M/N is cyclic
when some m in M has m^k outside N for 0 < k < [M:N].

All subgroups of a (small) group are found by closing under "add one more element", which reaches
every subgroup of a finite group.
"""
from itertools import product


def done(unit, note=""):
    print("ok", unit, note)


# ---------------------------------------------------------------- finite groups by table

class FG:
    def __init__(self, elems, mul, name=""):
        self.name = name
        self.el = list(elems)
        self.ix = {x: i for i, x in enumerate(self.el)}
        n = self.n = len(self.el)
        self.T = [[self.ix[mul(a, b)] for b in self.el] for a in self.el]
        self.e = next(i for i in range(n) if all(self.T[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.T[i][j] == self.e) for i in range(n)]
        self.G = frozenset(range(n))
        self.one = frozenset([self.e])
        self._subs = None
        self._normals = None

    # elements
    def m(self, *xs):
        r = self.e
        for x in xs:
            r = self.T[r][x]
        return r

    def conj(self, g, x):
        return self.m(g, x, self.inv[g])

    def comm(self, a, b):
        return self.m(a, b, self.inv[a], self.inv[b])

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.T[y][x], k + 1
        return k

    # subgroups
    def gen(self, gens):
        S, frontier, gens = {self.e}, [self.e], list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.T[g][x]
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return frozenset(S)

    def gens_of(self, H):
        gs, cur = [], self.one
        for h in sorted(H):
            if h not in cur:
                gs.append(h)
                cur = self.gen(gs)
        return gs

    def subgroups(self):
        if self._subs is None:
            subs, queue = {self.one}, [self.one]
            while queue:
                H = queue.pop()
                gH = self.gens_of(H)
                for g in range(self.n):
                    if g not in H:
                        K = self.gen(gH + [g])
                        if K not in subs:
                            subs.add(K)
                            queue.append(K)
            self._subs = subs
        return self._subs

    def maximal(self):
        prop = [H for H in self.subgroups() if H != self.G]
        return [H for H in prop if not any(H < K for K in prop)]

    def is_normal(self, H, within=None):
        W = self.G if within is None else within
        return all(self.conj(g, h) in H for g in W for h in H)

    def setprod(self, A, B):
        return frozenset(self.T[a][b] for a in A for b in B)

    def normals(self):
        if self._normals is None:
            ncl = {}
            for x in range(self.n):
                ncl[x] = self.gen({self.conj(g, x) for g in range(self.n)})
            S = {self.one} | set(ncl.values())
            changed = True
            while changed:
                changed = False
                L = list(S)
                for A in L:
                    for B in L:
                        P = self.setprod(A, B)
                        if P not in S:
                            S.add(P)
                            changed = True
            for N in S:
                assert self.gen(N) == N and self.is_normal(N)
            self._normals = S
        return self._normals

    def derived(self, H=None, K=None):
        H = self.G if H is None else H
        K = H if K is None else K
        return self.gen({self.comm(a, b) for a in H for b in K})

    def derived_series(self):
        s = [self.G]
        while True:
            D = self.derived(s[-1])
            if D == s[-1]:
                return s
            s.append(D)

    def is_solvable(self):
        return self.derived_series()[-1] == self.one

    def cyclic_quotient(self, M, N):
        """M/N is cyclic (N normal in M, N <= M)."""
        idx = len(M) // len(N)
        for x in M:
            k, y = 1, x
            while y not in N:
                y, k = self.T[y][x], k + 1
            if k == idx:
                return True
        return False

    def is_supersolvable(self):
        """By the definition: a chain of normal subgroups of G from 1 to G with cyclic steps."""
        Ns = self.normals()
        reached, frontier = {self.one}, [self.one]
        while frontier:
            new = []
            for N in frontier:
                for M in Ns:
                    if N < M and M not in reached and self.cyclic_quotient(M, N):
                        reached.add(M)
                        new.append(M)
            frontier = new
        return self.G in reached

    def chief_series(self):
        """All chief series, each listed from G down to 1."""
        Ns = sorted(self.normals(), key=len)
        covers = {N: [M for M in Ns if M < N and not any(M < L < N for L in Ns)] for N in Ns}
        out = []

        def walk(chain):
            if chain[-1] == self.one:
                out.append(list(chain))
                return
            for M in covers[chain[-1]]:
                walk(chain + [M])
        walk([self.G])
        return out

    def minimal_normals(self):
        Ns = [N for N in self.normals() if N != self.one]
        return [N for N in Ns if not any(M < N for M in Ns)]

    def has_order(self, d):
        return any(len(H) == d for H in self.subgroups())

    def sylow(self, p):
        n, q = self.n, 1
        while n % p == 0:
            n, q = n // p, q * p
        return [H for H in self.subgroups() if len(H) == q]

    def centre(self, H=None):
        H = self.G if H is None else H
        return frozenset(z for z in H if all(self.T[z][h] == self.T[h][z] for h in H))

    def is_abelian(self, H=None):
        H = self.G if H is None else H
        return all(self.T[a][b] == self.T[b][a] for a in H for b in H)


def factor_orders(series):
    """Orders of the factors of a series listed from G down to 1, read from the bottom up."""
    return [len(series[i]) // len(series[i + 1]) for i in range(len(series) - 1)][::-1]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def primes_of(n):
    return sorted({p for p in range(2, n + 1) if n % p == 0 and is_prime(p)})


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---------------------------------------------------------------- constructions

def pmul(a, b):
    return tuple(a[i] for i in b)


def perm_group(gens, name=""):
    n = len(gens[0])
    e = tuple(range(n))
    S, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = pmul(g, x)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return FG(sorted(S), pmul, name)


def cyc(n, *cycles):
    """A permutation of 0..n-1 from cycles written with points 1..n."""
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def symmetric(n):
    return perm_group([cyc(n, tuple(range(1, n + 1))), cyc(n, (1, 2))], f"S{n}")


def sign(p):
    n, seen, s = len(p), set(), 1
    for i in range(n):
        if i not in seen:
            j, L = i, 0
            while j not in seen:
                seen.add(j)
                j, L = p[j], L + 1
            s *= (-1) ** (L - 1)
    return s


def alternating(n):
    S = symmetric(n)
    return FG([p for p in S.el if sign(p) == 1], pmul, f"A{n}")


def metacyclic(m, n, t):
    """C_m x| C_n with y x y^-1 = x^t (needs t^n = 1 mod m): pairs (a, b) = x^a y^b."""
    assert pow(t, n, m) == 1

    def mul(u, v):
        (a, b), (c, d) = u, v
        return ((a + c * pow(t, b, m)) % m, (b + d) % n)
    return FG([(a, b) for a in range(m) for b in range(n)], mul, f"C{m}:C{n}")


def cyclic(n):
    return FG(list(range(n)), lambda a, b: (a + b) % n, f"C{n}")


def dihedral(n):
    """D_n of order 2n: pairs (k, f) meaning r^k s^f."""
    def mul(x, y):
        (a, f), (b, g) = x, y
        return ((a + (b if f == 0 else -b)) % n, (f + g) % 2)
    return FG([(k, f) for f in range(2) for k in range(n)], mul, f"D{n}")


def direct(G, H, name=""):
    return FG([(a, b) for a in range(G.n) for b in range(H.n)],
              lambda x, y: (G.T[x[0]][y[0]], H.T[x[1]][y[1]]), name or f"{G.name}x{H.name}")


def quaternion():
    # elements (sign, unit) with unit in 1, i, j, k
    tab = {('1', u): (1, u) for u in '1ijk'}
    tab.update({(u, '1'): (1, u) for u in '1ijk'})
    tab.update({('i', 'i'): (-1, '1'), ('j', 'j'): (-1, '1'), ('k', 'k'): (-1, '1'),
                ('i', 'j'): (1, 'k'), ('j', 'k'): (1, 'i'), ('k', 'i'): (1, 'j'),
                ('j', 'i'): (-1, 'k'), ('k', 'j'): (-1, 'i'), ('i', 'k'): (-1, 'j')})

    def mul(x, y):
        s, u = tab[(x[1], y[1])]
        return (x[0] * y[0] * s, u)
    return FG([(s, u) for s in (1, -1) for u in '1ijk'], mul, "Q8")


def dicyclic3():
    """C_3 x| C_4, the generator of C_4 inverting C_3: pairs (a, b) = x^a y^b."""
    def mul(x, y):
        (a, b), (c, d) = x, y
        return ((a + (c if b % 2 == 0 else -c)) % 3, (b + d) % 4)
    return FG([(a, b) for a in range(3) for b in range(4)], mul, "Dic3")


def matmul(A, B, p):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))


def mat_group(gens, p, name=""):
    n = len(gens[0])
    I = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    S, frontier = {I}, [I]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = matmul(g, x, p)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return FG(sorted(S), lambda a, b: matmul(a, b, p), name)


def affine_matrix_group(mats, p, name=""):
    """All maps v -> A v + b on F_p^n with A in the group generated by mats, b arbitrary."""
    L = mat_group(mats, p)
    n = len(mats[0])
    vecs = list(product(range(p), repeat=n))

    def app(A, v):
        return tuple(sum(A[i][k] * v[k] for k in range(n)) % p for i in range(n))

    def mul(x, y):
        (A, a), (B, b) = x, y
        Ab = app(A, b)
        return (matmul(A, B, p), tuple((Ab[i] + a[i]) % p for i in range(n)))
    return FG([(A, b) for A in L.el for b in vecs], mul, name), L


# finite fields F_q, q = p^k, elements as coefficient tuples modulo an irreducible polynomial


def field(q):
    """F_q as (elements, add, mul); for prime q the integers mod q."""
    if is_prime(q):
        els = [(a,) for a in range(q)]
        return els, (lambda a, b: ((a[0] + b[0]) % q,)), (lambda a, b: ((a[0] * b[0]) % q,)), q
    # irreducible polynomials x^k - c(x), written as x^k = c(x)
    red = {4: (2, (1, 1)),            # x^2 = 1 + x
           8: (2, (1, 1, 0)),         # x^3 = 1 + x
           9: (3, (2, 0))}            # x^2 = -1
    p, c = red[q]
    k = len(c)
    els = list(product(range(p), repeat=k))

    def add(a, b):
        return tuple((x + y) % p for x, y in zip(a, b))

    def mul(a, b):
        prod_ = [0] * (2 * k - 1)
        for i in range(k):
            for j in range(k):
                prod_[i + j] = (prod_[i + j] + a[i] * b[j]) % p
        for d in range(2 * k - 2, k - 1, -1):
            t, prod_[d] = prod_[d], 0
            for i in range(k):
                prod_[d - k + i] = (prod_[d - k + i] + t * c[i]) % p
        return tuple(prod_[:k])
    return els, add, mul, p


def affine_line(q):
    """AGL_1(F_q): maps t -> a t + b with a != 0."""
    els, add, mul, p = field(q)
    zero = els[0]
    one = tuple([1] + [0] * (len(zero) - 1))
    units = [a for a in els if a != zero]
    # the field axioms that matter: every non-zero element has an inverse
    assert all(any(mul(a, b) == one for b in units) for a in units), q

    def gmul(x, y):
        (a, b), (c, d) = x, y
        return (mul(a, c), add(mul(a, d), b))
    return FG([(a, b) for a in units for b in els], gmul, f"AGL1({q})")


def affine_mod(n, mults):
    """x -> a x + b mod n with a in the multiplicative group generated by mults."""
    A = {1}
    while True:
        B = A | {(a * m) % n for a in A for m in mults}
        if B == A:
            break
        A = B
    return FG([(a, b) for a in sorted(A) for b in range(n)],
              lambda x, y: ((x[0] * y[0]) % n, (x[0] * y[1] + x[1]) % n), f"aff{n}")


# ---------------------------------------------------------------- the groups

S3, S4, A4 = symmetric(3), symmetric(4), alternating(4)
D6 = dihedral(6)
G21 = affine_mod(7, [2])
Q8 = quaternion()
SL23 = mat_group([((1, 1), (0, 1)), ((1, 0), (1, 1))], 3, "SL2(3)")
C2A4 = direct(cyclic(2), A4, "C2xA4")
assert G21.n == 21 and SL23.n == 24 and C2A4.n == 24

# every group of order at most 11 (one of each isomorphism type; the list is the standard one,
# taken from the classification, so the checks below are instances of the lesson's proof)
small = [cyclic(n) for n in range(1, 12)] + [
    direct(cyclic(2), cyclic(2), "V4"), dihedral(3), direct(cyclic(4), cyclic(2), "C4xC2"),
    direct(direct(cyclic(2), cyclic(2)), cyclic(2), "C2^3"), dihedral(4), Q8,
    direct(cyclic(3), cyclic(3), "C3xC3"), dihedral(5)]
order12 = [cyclic(12), direct(cyclic(6), cyclic(2), "C6xC2"), D6, dicyclic3(), A4]
order24_bad = [S4, SL23, C2A4]


# ---------------------------------------------------------------- the pair

def pair():
    u = "grp.solvable.pair-normal-chains-in-d6-and-c7-c3"
    r, s = D6.ix[(1, 0)], D6.ix[(0, 1)]
    R2, R = D6.gen([D6.m(r, r)]), D6.gen([r])
    R3 = D6.gen([D6.m(r, r, r)])
    chain = [D6.G, R, R2, D6.one]
    assert all(D6.is_normal(H) for H in chain)
    assert factor_orders(chain) == [3, 2, 2]
    assert D6.conj(s, r) == D6.inv[r]
    assert D6.is_normal(R3) and factor_orders([D6.G, R, R3, D6.one]) == [2, 3, 2]
    assert R3 == D6.centre()
    # a Sylow 2-subgroup <s, r^3> and its conjugate by r, <r^2 s, r^3>, are different
    P2 = D6.gen([s, D6.m(r, r, r)])
    assert len(P2) == 4 and len(D6.sylow(2)) == 3
    rs_ = D6.m(r, s, D6.inv[r])
    assert rs_ == D6.ix[(2, 1)]
    P2r = frozenset(D6.conj(r, x) for x in P2)
    assert P2r == D6.gen([D6.ix[(2, 1)], D6.m(r, r, r)]) and P2r != P2
    # point stabilisers of the group of order 21: seven different subgroups of order 3
    stabs = {frozenset(i for i, (a, b) in enumerate(G21.el) if (a * x + b) % 7 == x) for x in range(7)}
    assert len(stabs) == 7 and all(len(H) == 3 for H in stabs)
    # order 21: translations normal, 7 Sylow 3-subgroups, normal subgroups 1, T, G
    T = frozenset(G21.ix[(1, b)] for b in range(7))
    assert G21.gen(T) == T and G21.is_normal(T)
    assert factor_orders([G21.G, T, G21.one]) == [7, 3]
    assert sorted(len(N) for N in G21.normals()) == [1, 7, 21]
    assert len(G21.sylow(3)) == 7 and len(G21.sylow(7)) == 1
    # 2^3 = 1 mod 7, so x -> 2x has order 3
    assert pow(2, 3, 7) == 1
    # A_4: normal subgroups 1, V4, A4 only, so no such chain
    assert sorted(len(N) for N in A4.normals()) == [1, 4, 12]
    assert not A4.is_supersolvable()
    assert D6.is_supersolvable() and G21.is_supersolvable()
    done(u)


# ---------------------------------------------------------------- statements, on many groups

def theorems_on_examples(groups):
    """Instances of the theorems; the general statements are proved in the lesson."""
    for G in groups:
        ss = G.is_supersolvable()
        cs = G.chief_series()
        prime_all = all(is_prime(f) for c in cs for f in factor_orders(c))
        prime_some = any(all(is_prime(f) for f in factor_orders(c)) for c in cs)
        assert ss == prime_all == prime_some, G.name
        # chief factors as multisets agree across chief series (Jordan-Holder for chief series)
        assert len({tuple(sorted(factor_orders(c))) for c in cs}) == 1, G.name
        if ss:
            assert G.is_solvable(), G.name
            assert all(is_prime(len(N)) for N in G.minimal_normals()), G.name
            # derived subgroup centralises every chief factor; G/C cyclic of order dividing p-1
            D = G.derived()
            for c in cs:
                for i in range(len(c) - 1):
                    H, K = c[i], c[i + 1]
                    assert all(G.comm(g, h) in K for g in D for h in H), G.name
                    p = len(H) // len(K)
                    C = frozenset(g for g in range(G.n) if all(G.comm(g, h) in K for h in H))
                    assert (p - 1) % (G.n // len(C)) == 0, G.name
                    assert G.cyclic_quotient(G.G, C), G.name
                # the series D cap G_i: each factor central in D modulo the next term
                Ds = [D & X for X in c]
                for i in range(len(c) - 1):
                    assert all(G.comm(x, y) in Ds[i + 1] for x in D for y in Ds[i]), G.name
            # a tower-ordered chief series; normal Sylow for the largest prime;
            # a normal subgroup of index the smallest prime
            assert any(factor_orders(c) == sorted(factor_orders(c), reverse=True) for c in cs), G.name
            if G.n > 1:
                ps = primes_of(G.n)
                assert len(G.sylow(ps[-1])) == 1, G.name
                assert any(G.n // len(N) == ps[0] for N in G.normals()), G.name
            if G.n <= 60:
                assert all(is_prime(G.n // len(M)) for M in G.maximal()), G.name
                assert all(G.has_order(d) for d in divisors(G.n)), G.name
    return len(groups)


# ---------------------------------------------------------------- definition and closure

def definition_and_closure():
    u = "grp.solvable.supersolvable-group"
    # infinite examples are argued in the text; finite: cyclic, abelian, dihedral groups
    for G in small + order12[:4]:
        assert G.is_supersolvable(), G.name
    done(u)
    u = "grp.solvable.supersolvable-closure"
    # subgroups and quotients: S3 x S3, products; A4 as an extension of V4 by C3
    S3S3 = direct(S3, S3, "S3xS3")
    assert S3S3.is_supersolvable()
    for H in D6.subgroups():
        sub = FG(sorted(H), lambda a, b: D6.T[a][b])
        assert sub.is_supersolvable()
    V4 = frozenset(x for x in A4.G if A4.order(x) <= 2)
    assert len(V4) == 4 and A4.is_normal(V4) and A4.is_abelian(V4)
    assert not A4.is_supersolvable() and A4.is_solvable()
    done(u, "(instances)")


def false_statements():
    u = "grp.solvable.false-supersolvable-closed-under-extensions"
    V4 = frozenset(x for x in A4.G if A4.order(x) <= 2)
    assert A4.is_normal(V4) and len(A4.G) // len(V4) == 3
    # V4 supersolvable (abelian), A4/V4 of order 3, A4 not supersolvable
    V = FG(sorted(V4), lambda a, b: A4.T[a][b])
    assert V.is_supersolvable() and not A4.is_supersolvable()
    # the spliced series A4 > V4 > <(12)(34)> > 1: the last term is not normal in A4
    t = A4.ix[cyc(4, (1, 2), (3, 4))]
    L = A4.gen([t])
    assert A4.is_normal(L, within=V4) and not A4.is_normal(L)
    # least order: every group of order < 12 is supersolvable
    for G in small:
        assert G.is_supersolvable(), G.name
    done(u)

    u = "grp.solvable.false-cyclic-subnormal-series-is-supersolvable"
    chain = [A4.G, V4, L, A4.one]
    assert all(A4.is_normal(chain[i + 1], within=chain[i]) for i in range(3))
    assert all(A4.cyclic_quotient(chain[i], chain[i + 1]) for i in range(3))
    assert factor_orders(chain) == [2, 2, 3]
    done(u)

    u = "grp.solvable.false-subgroups-of-every-order-implies-supersolvable"
    assert all(S4.has_order(d) for d in divisors(24)) and not S4.is_supersolvable()
    assert all(C2A4.has_order(d) for d in divisors(24)) and not C2A4.is_supersolvable()
    assert not SL23.has_order(12) and not SL23.is_supersolvable()
    assert not A4.has_order(6)
    done(u)

    u = "grp.solvable.false-sylow-for-smallest-prime-is-normal"
    assert S3.is_supersolvable() and len(S3.sylow(2)) == 3 and len(S3.sylow(3)) == 1
    done(u)

    u = "grp.solvable.false-minimal-normal-prime-order-implies-supersolvable"
    mins = SL23.minimal_normals()
    assert len(mins) == 1 and len(mins[0]) == 2
    minusI = SL23.ix[((2, 0), (0, 2))]
    assert mins[0] == frozenset([SL23.e, minusI]) and SL23.centre() == mins[0]
    Q = [N for N in SL23.normals() if len(N) == 8][0]
    assert not SL23.is_abelian(Q) and [x for x in Q if SL23.order(x) == 2] == [minusI]
    assert sorted(len(N) for N in SL23.normals()) == [1, 2, 8, 24]
    cs = SL23.chief_series()
    assert len(cs) == 1 and factor_orders(cs[0]) == [2, 4, 3]
    assert not SL23.is_supersolvable()
    done(u)

    u = "grp.solvable.false-supersolvable-has-normal-subgroup-of-every-order"
    assert sorted(len(N) for N in S3.normals()) == [1, 3, 6]
    done(u)

    u = "grp.solvable.false-converse-of-derived-subgroup-theorem"
    assert A4.derived() == V4 and A4.is_abelian(A4.derived())
    cs = A4.chief_series()
    assert len(cs) == 1 and cs[0] == [A4.G, V4, A4.one]
    for i in range(len(cs[0]) - 1):
        H, K = cs[0][i], cs[0][i + 1]
        assert all(A4.comm(g, h) in K for g in V4 for h in H)
    # an element of order 3 permutes the three involutions of V4 cyclically
    c = A4.ix[cyc(4, (1, 2, 3))]
    invs = [x for x in V4 if x != A4.e]
    images = [A4.conj(c, x) for x in invs]
    assert sorted(images) == sorted(invs) and all(images[k] != invs[k] for k in range(3))
    done(u)

    u = "grp.solvable.false-largest-prime-sylow-normal-in-solvable-group"
    assert A4.is_solvable() and len(A4.sylow(3)) == 4
    assert S4.is_solvable() and len(S4.sylow(3)) == 4
    done(u)


# ---------------------------------------------------------------- examples

def examples():
    u = "grp.solvable.eg-dihedral-groups-supersolvable"
    for n in range(3, 16):
        D = dihedral(n)
        R = D.gen([D.ix[(1, 0)]])
        assert D.is_normal(R) and all(D.is_normal(H) for H in D.subgroups() if H <= R)
        assert D.is_supersolvable(), n
        p = primes_of(2 * n)[-1]
        assert len(D.sylow(p)) == 1
    assert len(S3.sylow(2)) == 3
    done(u, "(n = 3..15)")

    u = "grp.solvable.eg-a4-not-supersolvable"
    V4 = frozenset(x for x in A4.G if A4.order(x) <= 2)
    assert A4.minimal_normals() == [V4]
    assert not A4.has_order(6)
    maxs = A4.maximal()
    assert sorted(len(M) for M in maxs) == [3, 3, 3, 3, 4]
    assert len(A4.sylow(3)) == 4
    assert sorted(len(H) for H in A4.subgroups()) == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12]
    assert all(A4.is_abelian(H) for H in A4.subgroups() if H != A4.G)
    assert A4.is_solvable() and not A4.is_supersolvable()
    done(u)

    u = "grp.solvable.eg-s4-has-subgroups-of-every-order"
    assert sorted({len(H) for H in S4.subgroups()}) == divisors(24)
    named = [S4.gen([S4.ix[cyc(4, (1, 2))]]), S4.gen([S4.ix[cyc(4, (1, 2, 3))]]),
             frozenset(x for x in S4.G if S4.el[x][3] == 3),
             S4.gen([S4.ix[cyc(4, (1, 2, 3, 4))], S4.ix[cyc(4, (1, 3))]])]
    assert [len(H) for H in named] == [2, 3, 6, 8] and all(H in S4.subgroups() for H in named)
    V4s = frozenset(S4.ix[p] for p in [cyc(4), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))])
    A4s = frozenset(x for x in S4.G if sign(S4.el[x]) == 1)
    assert V4s in S4.normals() and A4s in S4.normals() and len(A4s) == 12
    assert S4.chief_series() == [[S4.G, A4s, V4s, S4.one]]
    assert len(S4.subgroups()) == 30
    assert sorted(len(N) for N in S4.normals()) == [1, 4, 12, 24]
    assert sorted(len(M) for M in S4.maximal()) == [6, 6, 6, 6, 8, 8, 8, 12]
    assert not S4.is_supersolvable()
    done(u)


# ---------------------------------------------------------------- exercises

def exercises():
    # 01: Q8, S3 x C3, C2 x A4
    u = "x.grp.solvable.supersolvable-groups.01"
    # Q8 > <i> > <-1> > 1
    i, m1 = Q8.ix[(1, 'i')], Q8.ix[(-1, '1')]
    ch = [Q8.G, Q8.gen([i]), Q8.gen([m1]), Q8.one]
    assert all(Q8.is_normal(H) for H in ch) and factor_orders(ch) == [2, 2, 2]
    S3C3 = direct(S3, cyclic(3), "S3xC3")
    a = S3.ix[cyc(3, (1, 2, 3))]
    A3 = S3.gen([a])
    P = frozenset(S3C3.ix[(x, 0)] for x in A3)
    PZ = frozenset(S3C3.ix[(x, k)] for x in A3 for k in range(3))
    ch = [S3C3.G, PZ, P, S3C3.one]
    assert all(S3C3.gen(H) == H and S3C3.is_normal(H) for H in ch)
    assert factor_orders(ch) == [3, 3, 2]
    assert S3C3.is_supersolvable() and not C2A4.is_supersolvable()
    done(u)

    # 03: orders pq and p^2 q
    u = "x.grp.solvable.supersolvable-groups.03"
    for G in [S3, dihedral(5), dihedral(7), G21, affine_mod(11, [3]), affine_mod(13, [3]),
              dicyclic3(), dihedral(9), affine_mod(5, [2]), direct(S3, cyclic(3))]:
        assert G.is_supersolvable(), G.name
    assert affine_mod(13, [3]).n == 39 and affine_mod(5, [2]).n == 20
    assert not A4.is_supersolvable()
    done(u, "(instances)")

    # 04: chief series of D6
    u = "x.grp.solvable.supersolvable-groups.04"
    cs = D6.chief_series()
    assert len(cs) == 4
    fo = sorted(tuple(factor_orders(c)) for c in cs)
    assert fo == [(2, 3, 2), (3, 2, 2), (3, 2, 2), (3, 2, 2)]
    assert sum(1 for c in cs if factor_orders(c) == [3, 2, 2]) == 3
    assert sorted(len(N) for N in D6.normals()) == [1, 2, 3, 6, 6, 6, 12]
    done(u)

    # 06: A4 is the least group that is not supersolvable while all proper subgroups are
    u = "x.grp.solvable.supersolvable-groups.06"
    for H in A4.subgroups():
        if H != A4.G:
            assert FG(sorted(H), lambda x, y: A4.T[x][y]).is_supersolvable()
    for G in small:
        assert G.is_supersolvable()
    done(u)

    # 07: order 12
    u = "x.grp.solvable.supersolvable-groups.07"
    for G in order12:
        ss = G.is_supersolvable()
        assert ss == (len(G.sylow(3)) == 1) == G.has_order(6), G.name
    assert [G.is_supersolvable() for G in order12] == [True, True, True, True, False]
    done(u, "(the five groups of order 12)")

    # 11: order 54, supersolvable with non-abelian derived subgroup
    u = "x.grp.solvable.supersolvable-groups.11"
    X = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
    Y = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
    Dm = ((1, 0, 0), (0, 2, 0), (0, 0, 1))
    G54 = mat_group([X, Y, Dm], 3, "G54")
    assert G54.n == 54
    U = G54.gen([G54.ix[X], G54.ix[Y]])
    assert len(U) == 27 and not G54.is_abelian(U)
    assert G54.derived() == U
    assert G54.is_supersolvable()
    Z = G54.centre(U)
    assert len(Z) == 3
    XZ = G54.gen([G54.ix[X]] + list(Z))
    ch = [G54.G, U, XZ, Z, G54.one]
    assert all(G54.is_normal(H) for H in ch) and factor_orders(ch) == [3, 3, 3, 2]
    xi, di, yi = G54.ix[X], G54.ix[Dm], G54.ix[Y]
    zi = G54.ix[((1, 0, 1), (0, 1, 0), (0, 0, 1))]
    assert G54.comm(xi, di) == G54.m(xi, xi) and G54.m(xi, xi, xi) == G54.e
    assert G54.comm(xi, yi) == zi and Z == G54.gen([zi]) and Z == G54.centre()
    assert G54.el[G54.m(xi, yi)] == ((1, 1, 1), (0, 1, 1), (0, 0, 1))
    assert G54.el[G54.m(yi, xi)] == ((1, 1, 0), (0, 1, 1), (0, 0, 1))
    assert G54.conj(yi, xi) == G54.m(xi, G54.inv[zi])
    assert G54.conj(di, xi) == G54.inv[xi] and G54.conj(di, yi) == G54.inv[yi] and G54.conj(di, zi) == zi
    assert len(XZ) == 9 and G54.derived(U, XZ) <= Z
    assert XZ == frozenset(i for i in U if G54.el[i][1][2] == 0)
    for a_ in range(3):
        for b_ in range(3):
            w = G54.m(*([xi] * a_ + [yi] * b_))
            assert G54.el[w] == ((1, a_, (a_ * b_) % 3), (0, 1, b_), (0, 0, 1))
    # derived subgroup of U is Z, and Z is central in U: the series of the theorem
    assert G54.derived(U) == Z
    done(u)

    # 12: affine groups
    u = "x.grp.solvable.supersolvable-groups.12"
    for q in [2, 3, 5, 7, 11, 13]:
        assert affine_line(q).is_supersolvable(), q
    for q in [4, 8, 9]:
        G = affine_line(q)
        T = frozenset(i for i, (a, b) in enumerate(G.el) if a == tuple([1] + [0] * (len(a) - 1)))
        assert len(T) == q and G.is_normal(T)
        assert T in G.minimal_normals(), q
        assert not G.is_supersolvable(), q
        assert G.is_solvable()
        # the stabiliser of 0 is maximal of index q
        S0 = frozenset(i for i, (a, b) in enumerate(G.el) if b == G.el[0][1])
        assert len(S0) == q - 1 and S0 in G.maximal(), q
    # T x| F_3^* inside AGL_1(F_9), of order 18, is supersolvable
    G9 = affine_line(9)
    one9 = (1, 0)
    sub = frozenset(i for i, (a, b) in enumerate(G9.el) if a in [one9, (2, 0)])
    assert len(sub) == 18 and G9.gen(sub) == sub
    assert FG(sorted(sub), lambda x, y: G9.T[x][y]).is_supersolvable()
    # AGL_1(F_4) acts on the 4 field elements by even permutations, so it is A_4 on those points
    G = affine_line(4)
    els, add, mul, _ = field(4)
    perms = []
    for (a, b) in G.el:
        perms.append(tuple(els.index(add(mul(a, t), b)) for t in els))
    assert len(set(perms)) == 12 and all(sign(p) == 1 for p in perms)
    done(u, "(q = 2, 3, 5, 7, 11, 13 and 4, 8, 9)")

    # 13: the chain supersolvable -> every order -> solvable, strict
    u = "x.grp.solvable.supersolvable-groups.13"
    assert all(S4.has_order(d) for d in divisors(24)) and not S4.is_supersolvable()
    assert A4.is_solvable() and not A4.has_order(6)
    done(u)

    # 16: order 200, product of two normal supersolvable subgroups
    u = "x.grp.solvable.supersolvable-groups.16"
    I_ = ((2, 0), (0, 3))
    J_ = ((0, 1), (4, 0))
    G200, Qm = affine_matrix_group([I_, J_], 5, "F5^2 x| Q8")
    assert Qm.n == 8 and not Qm.is_abelian() and G200.n == 200
    assert matmul(I_, I_, 5) == ((4, 0), (0, 4)) == matmul(J_, J_, 5)
    Ix, Jx = Qm.ix[I_], Qm.ix[J_]
    assert Qm.m(Ix, Jx) == Qm.inv[Qm.m(Jx, Ix)]
    zero = (0, 0)
    V = frozenset(i for i, (A, b) in enumerate(G200.el) if A == Qm.el[Qm.e])
    assert len(V) == 25 and G200.is_normal(V)
    Ai = frozenset(i for i, (A, b) in enumerate(G200.el) if A in {Qm.el[x] for x in Qm.gen([Ix])})
    Bj = frozenset(i for i, (A, b) in enumerate(G200.el) if A in {Qm.el[x] for x in Qm.gen([Jx])})
    assert len(Ai) == len(Bj) == 100
    assert G200.is_normal(Ai) and G200.is_normal(Bj)
    assert G200.setprod(Ai, Bj) == G200.G
    for H in (Ai, Bj):
        sub = FG(sorted(H), lambda x, y: G200.T[x][y])
        assert sub.is_supersolvable()
    assert not G200.is_supersolvable()
    assert V in G200.minimal_normals()
    # eigenvectors: i fixes the axes, j the lines through (1, 2) and (1, 3)
    def app(A, v):
        return tuple(sum(A[r][k] * v[k] for k in range(2)) % 5 for r in range(2))
    assert app(I_, (1, 0)) == (2, 0) and app(I_, (0, 1)) == (0, 3)
    assert app(J_, (1, 2)) == (2, 4) and app(J_, (1, 3)) == (3, 4)
    assert (2 * 2) % 5 == 4 and (3 * 3) % 5 == 4
    done(u)

    # 17: subgroups of S4 that are supersolvable
    u = "x.grp.solvable.supersolvable-groups.17"
    from collections import Counter
    assert Counter(len(H) for H in S4.subgroups()) == Counter({1: 1, 2: 9, 3: 4, 4: 7, 6: 4, 8: 3, 12: 1, 24: 1})
    good = [H for H in S4.subgroups() if FG(sorted(H), lambda x, y: S4.T[x][y]).is_supersolvable()]
    assert len(good) == 28
    bad = [H for H in S4.subgroups() if H not in good]
    assert sorted(len(H) for H in bad) == [12, 24]
    done(u)

    # 18: order 36
    u = "x.grp.solvable.supersolvable-groups.18"
    S3S3 = direct(S3, S3, "S3xS3")
    assert S3S3.n == 36 and S3S3.is_supersolvable()
    R = ((0, 2), (1, 0))  # (x, y) -> (-y, x), order 4, no eigenvector over F_3
    G36, L = affine_matrix_group([R], 3, "C3^2 x| C4")
    assert G36.n == 36 and L.n == 4
    V = frozenset(i for i, (A, b) in enumerate(G36.el) if A == L.el[L.e])
    assert V in G36.minimal_normals() and not G36.is_supersolvable()
    assert len(G36.sylow(3)) == 1 and len(S3S3.sylow(3)) == 1
    # x^2 + 1 has no root mod 3
    assert all((t * t + 1) % 3 for t in range(3))
    done(u)

    # 19: groups of order 30 (instances: the four groups of order 30)
    u = "x.grp.solvable.supersolvable-groups.19"
    for G in [cyclic(30), dihedral(15), direct(S3, cyclic(5)), direct(dihedral(5), cyclic(3))]:
        assert G.n == 30 and G.is_supersolvable()
        C15 = [H for H in G.subgroups() if len(H) == 15]
        assert len(C15) == 1 and G.cyclic_quotient(C15[0], G.one)
    assert 6 * 4 + 10 * 2 > 30
    done(u, "(the four groups of order 30)")

    # 15 and 20: groups of order less than 24 that are not supersolvable
    u = "x.grp.solvable.supersolvable-groups.20"
    for G in small:
        assert G.is_supersolvable()
    for G in order12[:4]:
        assert G.is_supersolvable()
    assert [len(N) for N in A4.minimal_normals()] == [4]
    extra = [direct(cyclic(9), cyclic(2)), direct(cyclic(3), cyclic(6)), dihedral(9),
             direct(S3, cyclic(3)), affine_matrix_group([((2, 0), (0, 2))], 3)[0],
             dihedral(10), affine_mod(5, [2]), metacyclic(5, 4, 4), direct(cyclic(5), cyclic(4)),
             direct(direct(cyclic(5), cyclic(2)), cyclic(2)), cyclic(15), G21, dihedral(7),
             dihedral(11), cyclic(14), cyclic(21), cyclic(22)]
    assert sorted(G.n for G in extra) == [14, 14, 15, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 21, 21, 22, 22]
    for G in extra:
        assert G.is_supersolvable(), G.name
    done(u, "(instances of orders 12 to 22)")


def main():
    pair()
    definition_and_closure()
    groups = small + order12 + order24_bad + [S3, G21, dihedral(7), direct(S3, S3), Q8,
                                             affine_mod(5, [2]), affine_mod(7, [3]),
                                             direct(S3, cyclic(3))]
    n = theorems_on_examples(groups)
    print(f"ok theorems of the lesson on {n} groups (instances only):",
          "grp.solvable.supersolvable-chief-factors, grp.solvable.supersolvable-derived-subgroup,",
          "grp.solvable.supersolvable-sylow-tower, grp.solvable.supersolvable-maximal-subgroups-prime-index,",
          "grp.solvable.supersolvable-subgroups-of-every-order")
    false_statements()
    examples()
    exercises()


if __name__ == "__main__":
    main()
