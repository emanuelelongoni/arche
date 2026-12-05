"""Checks of the concrete claims in 05-sylow-in-concrete-groups.md.

Run from the cluster directory: python3 checks/sylow_in_concrete_groups.py
A permutation of n points is a tuple t with t[i] the image of i. Points are numbered from 0 here;
the lesson numbers the points of S_n from 1 and the points of W_k and of Z/p from 0.
The product mul(a, b) applies b first and a last, as in the lesson. sympy is used only to
cross-check orders of Sylow subgroups; no claim rests on its convention for products.
Matrices over F_q (q prime) are tuples of rows; they act on column vectors.
"""
from itertools import combinations, permutations, product
from math import comb, factorial, gcd

from sympy import isprime
from sympy.combinatorics import Permutation, PermutationGroup, SymmetricGroup


def say(unit, msg):
    print(f"{unit}: {msg}")


# --- permutations -----------------------------------------------------------------------
def perm(cycles, n, base=1):
    """The permutation of n points with the given cycles, written with points base, base+1, ..."""
    t = list(range(n))
    for c in cycles:
        c = [x - base for x in c]
        for i, x in enumerate(c):
            t[x] = c[(i + 1) % len(c)]
    return tuple(t)


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    t = [0] * len(a)
    for i, x in enumerate(a):
        t[x] = i
    return tuple(t)


def conj(g, h):
    return mul(mul(g, h), inv(g))


def order(a):
    e, k, x = tuple(range(len(a))), 1, a
    while x != e:
        x, k = mul(x, a), k + 1
    return k


def closure(gens, n):
    e = tuple(range(n))
    seen, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return frozenset(seen)


def conj_set(g, H):
    return frozenset(conj(g, h) for h in H)


def sign(a):
    seen, s = set(), 1
    for i in range(len(a)):
        if i in seen:
            continue
        j, L = i, 0
        while j not in seen:
            seen.add(j)
            j, L = a[j], L + 1
        s *= (-1) ** (L - 1)
    return s


def sym(n):
    return [tuple(p) for p in permutations(range(n))]


def alt(n):
    return [a for a in sym(n) if sign(a) == 1]


def normaliser(G, H):
    gens = list(H)
    return [g for g in G if all(conj(g, h) in H for h in gens)]


def conjugates(G, H):
    return {conj_set(g, H) for g in G}


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vp_fact(n, p):
    return sum(vp(m, p) for m in range(1, n + 1))


def p_part(n, p):
    return p ** vp(n, p)


def digits(n, p):
    d = []
    while n:
        d.append(n % p)
        n //= p
    return d


def is_abelian(H):
    H = list(H)
    return all(mul(a, b) == mul(b, a) for a in H for b in H)


def centre(H):
    return [z for z in H if all(mul(z, h) == mul(h, z) for h in H)]


def cycles_of(a):
    seen, out = set(), []
    for i in range(len(a)):
        if i in seen:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = a[j]
        out.append(c)
    return out


# --- W_k: the triangular digit maps on p^k points -----------------------------------------
def digit_tuple(x, p, k):
    """x = x_1 p^(k-1) + ... + x_k, leading digit first."""
    return tuple((x // p ** (k - 1 - j)) % p for j in range(k))


def from_digits(d, p):
    x = 0
    for t in d:
        x = x * p + t
    return x


def W(p, k):
    """All maps (x_1, ..., x_k) -> (x_1 + f_1, x_2 + f_2(x_1), ..., x_k + f_k(x_1..x_{k-1}))."""
    n = p ** k
    domains = [list(product(range(p), repeat=j)) for j in range(k)]
    choices = [list(product(range(p), repeat=len(domains[j]))) for j in range(k)]
    out = set()
    for fs in product(*choices):
        tables = [dict(zip(domains[j], fs[j])) for j in range(k)]
        img = []
        for x in range(n):
            d = digit_tuple(x, p, k)
            img.append(from_digits(tuple((d[j] + tables[j][d[:j]]) % p for j in range(k)), p))
        out.add(tuple(img))
    return frozenset(out)


def W_block_gens(p, k):
    """Generators of the block form: the block shift x -> x + p^(k-1) and W_{k-1} on block 0."""
    n = p ** k
    m = p ** (k - 1)
    shift = tuple((x + m) % n for x in range(n))
    gens = [shift]
    if k > 1:
        for w in W(p, k - 1):
            gens.append(tuple(w[x] if x < m else x for x in range(n)))
    return gens


# ======================================================================================
# The pair
# ======================================================================================
U = "grp.sylow.pair-squares-and-lines"
S4 = sym(4)
sq = closure([perm([(1, 2, 3, 4)], 4), perm([(1, 3)], 4)], 4)
listed = {perm(c, 4) for c in [[], [(1, 2, 3, 4)], [(1, 3), (2, 4)], [(1, 4, 3, 2)], [(1, 3)], [(2, 4)],
                                [(1, 2), (3, 4)], [(1, 4), (2, 3)]]}
assert sq == listed and len(sq) == 8, U
splittings = [frozenset([frozenset([0, 1]), frozenset([2, 3])]), frozenset([frozenset([0, 2]), frozenset([1, 3])]),
              frozenset([frozenset([0, 3]), frozenset([1, 2])])]


def stab_split(G, sp):
    return frozenset(g for g in G if frozenset(frozenset(g[x] for x in b) for b in sp) == sp)


stabs = [stab_split(S4, sp) for sp in splittings]
assert stabs[1] == sq, U                       # the square 1,2,3,4 has diagonals 13 and 24
assert all(len(s) == 8 for s in stabs) and len(set(stabs)) == 3, U
t13 = perm([(1, 3)], 4)
assert t13 in stabs[1] and t13 not in stabs[0] and t13 not in stabs[2], U   # (1 3) keeps 13|24 only
for i_sp, st in enumerate(stabs):                                           # each P_Pi has a transposition keeping only Pi
    assert any(len(cycles_of(g)) == 3 and all((g in stabs[j]) == (j == i_sp) for j in range(3)) for g in st), U
# every subgroup of order 8 of S_4 is one of these: closures of pairs of 2-elements
two_el = [g for g in S4 if order(g) in (1, 2, 4)]
subs8 = {closure([a, b], 4) for a in two_el for b in two_el}
subs8 = {H for H in subs8 if len(H) == 8}
assert subs8 == set(stabs), U
assert conjugates(S4, sq) == set(stabs), U
assert len(normaliser(S4, sq)) == 8, U
assert 24 == 8 * 3, U

# GL_2(F_3)
q = 3


def mmul(A, B, q):
    n = len(A)
    return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(n)) % q for j in range(n)) for i in range(n))


def det(A, q):
    n = len(A)
    if n == 1:
        return A[0][0] % q
    s = 0
    for j in range(n):
        minor = tuple(tuple(A[i][c] for c in range(n) if c != j) for i in range(1, n))
        s += (-1) ** j * A[0][j] * det(minor, q)
    return s % q


def GL(n, q):
    out = []
    for ent in product(range(q), repeat=n * n):
        A = tuple(tuple(ent[i * n:(i + 1) * n]) for i in range(n))
        if det(A, q) != 0:
            out.append(A)
    return out


def ident(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


_INV = {}


def minv(A, q):
    """The inverse of A, as the power A^(k-1) where k is the order of A; memoised."""
    key = (A, q)
    if key not in _INV:
        I = ident(len(A))
        powers = [I]
        x = A
        while x != I:
            powers.append(x)
            x = mmul(x, A, q)
        _INV[key] = powers[-1]
    return _INV[key]


def morder(A, q):
    I = ident(len(A))
    x, k = A, 1
    while x != I:
        x, k = mmul(x, A, q), k + 1
    return k


def mconj(g, h, q):
    return mmul(mmul(g, h, q), minv(g, q), q)


def apply(A, v, q):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) % q for i in range(len(A)))


def mclosure(gens, q):
    n = len(gens[0])
    I = ident(n)
    seen, frontier = {I}, [I]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mmul(g, x, q)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return frozenset(seen)


G23 = GL(2, 3)
assert len(G23) == 48, U
lines3 = {}
for v in product(range(3), repeat=2):
    if v != (0, 0):
        L = frozenset(tuple((c * x) % 3 for x in v) for c in range(3))
        lines3[L] = True
lines3 = list(lines3)
assert len(lines3) == 4, U


def transvections_of(L, G, q):
    """g fixing every vector of L and with g w - w in L for every w."""
    out = []
    vecs = list(product(range(q), repeat=2))
    for g in G:
        if all(apply(g, v, q) == v for v in L) and all(
                tuple((a - b) % q for a, b in zip(apply(g, w, q), w)) in L for w in vecs):
            out.append(g)
    return frozenset(out)


PL = {L: transvections_of(L, G23, 3) for L in lines3}
assert all(len(P) == 3 for P in PL.values()) and len(set(PL.values())) == 4, U
el3 = [g for g in G23 if morder(g, 3) == 3]
assert len(el3) == 8, U
subs3 = {mclosure([g], 3) for g in el3}
assert subs3 == set(PL.values()), U
Ustd = frozenset([((1, b), (0, 1)) for b in range(3)])
L1 = frozenset([(0, 0), (1, 0), (2, 0)])
assert PL[L1] == Ustd, U
for L, P in PL.items():
    N = [g for g in G23 if frozenset(mconj(g, h, 3) for h in P) == P]
    stabL = [g for g in G23 if frozenset(apply(g, v, 3) for v in L) == L]
    assert set(N) == set(stabL) and len(N) == 12, U
    assert len(G23) // len(N) == 4, U
# sigma P_Pi sigma^-1 = P_sigma(Pi)
for sg in S4:
    for sp, st in zip(splittings, stabs):
        img_sp = frozenset(frozenset(sg[x] for x in b) for b in sp)
        assert conj_set(sg, st) == stab_split(S4, img_sp), U
vecs2 = list(product(range(3), repeat=2))
for L, P in PL.items():
    v = sorted(x for x in L if any(x))[0]
    w = next(x for x in vecs2 if x not in L)
    h = ((v[0], w[0]), (v[1], w[1]))
    assert det(h, 3) != 0 and frozenset(mconj(h, u, 3) for u in Ustd) == P, U
    for g in P:
        if g != ident(2):
            assert {x for x in vecs2 if apply(g, x, 3) == x} == set(L), U
    for g in G23:
        assert frozenset(mconj(g, x, 3) for x in P) == PL[frozenset(apply(g, x, 3) for x in L)], U
assert frozenset(g for g in G23 if frozenset(apply(g, x, 3) for x in L1) == L1) == frozenset(g for g in G23 if g[1][0] == 0), U
say(U, "S_4: three subgroups of order 8, the splitting stabilisers, self-normalising; GL_2(F_3): four of order 3, one per line, normaliser = line stabiliser of order 12")

# ======================================================================================
# grp.sylow.sylow-of-sn
# ======================================================================================
U = "grp.sylow.sylow-of-sn"
for p in [2, 3, 5, 7, 11, 13]:
    for n in range(1, 121):
        leg = 0
        pk = p
        while pk <= n:
            leg += n // pk
            pk *= p
        assert leg == vp_fact(n, p) == (n - sum(digits(n, p))) // (p - 1), U
        assert (n - sum(digits(n, p))) % (p - 1) == 0, U
        d = digits(n, p)
        assert vp_fact(n, p) == sum(a * (p ** j - 1) // (p - 1) for j, a in enumerate(d)), U
Wcache = {}
for p, k in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (2, 4)]:
    Wk = W(p, k)
    Wcache[(p, k)] = Wk
    n = p ** k
    e = (p ** k - 1) // (p - 1)
    assert len(Wk) == p ** e == p_part(factorial(n), p), U
    assert e == sum(p ** j for j in range(k)), U
    if len(Wk) <= 2000:
        assert all(mul(a, b) in Wk for a in Wk for b in Wk), U
    else:
        sample = list(Wk)[:150]
        assert all(mul(a, b) in Wk for a in sample for b in sample), U
    assert all(inv(a) in Wk for a in Wk), U
    assert closure(W_block_gens(p, k), n) == Wk, U
    # block form: every element moves the p blocks by a shift
    m = p ** (k - 1)
    for g in list(Wk)[:300]:
        sh = (g[0] // m) % p
        for t in range(p):
            assert {g[x] // m for x in range(t * m, (t + 1) * m)} == {(t + sh) % p}, U
    assert len(Wk) == p * (len(Wcache[(p, k - 1)]) if k > 1 else 1) ** p, U
    G = SymmetricGroup(n)
    if n <= 16:
        assert G.sylow_subgroup(p).order() == len(Wk), U
# W_2 for p = 2 is the stabiliser of the splitting {0,1 | 2,3}
assert Wcache[(2, 2)] == stabs[0], U
# general n: the product of copies of W_j on disjoint blocks
for p in [2, 3, 5, 7]:
    for n in range(1, 11):
        d = digits(n, p)
        size = 1
        for j, a in enumerate(d):
            size *= (p ** ((p ** j - 1) // (p - 1))) ** a
        assert size == p_part(factorial(n), p), U
        assert SymmetricGroup(n).sylow_subgroup(p).order() == size, U
say(U, "Legendre = digit formula for p <= 13, n <= 120; W_k closed, of order the p-part of (p^k)!, block form; products for n <= 10")

# Proof B: the recursion and the index of the block stabiliser
for p in [2, 3, 5, 7]:
    for k in range(1, 6):
        assert vp_fact(p ** k, p) == p * vp_fact(p ** (k - 1), p) + 1, U
for p in [2, 3, 5]:
    for n in range(1, 61):
        d = digits(n, p)
        denom = 1
        for j, a in enumerate(d):
            denom *= factorial(p ** j) ** a
        assert (factorial(n) // denom) % p != 0, U
        # removing blocks smallest first: each binomial is the remaining count of that size mod p
        N = n
        for j, a in enumerate(d):
            for left in range(a, 0, -1):
                assert N % (p ** j) == 0, U
                M = N // p ** j
                assert M % p == left % p != 0, U
                assert comb(N, p ** j) % p == M % p, U
                N -= p ** j
        assert N == 0, U
for p in [2, 3, 5, 7]:
    assert len(W(p, 1)) == p and vp_fact(p, p) == p * 0 + 1 == 1, U + ".proof-recursion-and-index"
say(U + ".proof-recursion-and-index", "v((p^k)!) = p v((p^(k-1))!) + 1; block stabiliser index prime to p, binomial by binomial, n <= 60")

# ======================================================================================
# grp.sylow.sylow-of-sp
# ======================================================================================
U = "grp.sylow.sylow-of-sp"
for p in [2, 3, 5, 7]:
    Sp = sym(p)
    pcyc = [g for g in Sp if len(cycles_of(g)) == 1]
    assert len(pcyc) == factorial(p - 1), U
    subs = {closure([g], p) for g in pcyc}
    assert all(len(H) == p for H in subs), U
    assert len(subs) == factorial(p - 2), U
    assert all(len([g for g in H if len(cycles_of(g)) == 1]) == p - 1 for H in subs), U
    c = tuple((x + 1) % p for x in range(p))
    P = closure([c], p)
    N = normaliser(Sp, P)
    assert len(N) == p * (p - 1), U
    aff = {tuple((a * x + b) % p for x in range(p)) for a in range(1, p) for b in range(p)}
    assert set(N) == aff, U
    C = [g for g in Sp if mul(g, c) == mul(c, g)]
    assert set(C) == set(P), U
    # conjugating c by x -> ax + b gives x -> x + a
    for g in aff:
        a = (g[1] - g[0]) % p
        assert conj(g, c) == tuple((x + a) % p for x in range(p)), U
    assert len(Sp) // len(N) == factorial(p - 2), U
for p in [q for q in range(2, 200) if isprime(q)]:
    assert factorial(p - 2) % p == 1 % p, U
    assert (factorial(p - 1) + 1) % p == 0, U
say(U, "p <= 7: (p-1)! p-cycles, (p-2)! subgroups, normaliser = affine maps of order p(p-1), centraliser = <c>; Wilson for p < 200")

# ======================================================================================
# grp.sylow.sylow-of-gl
# ======================================================================================
U = "grp.sylow.sylow-of-gl"


def subspaces(n, q):
    vecs = list(product(range(q), repeat=n))
    subs = set()
    for r in range(0, n + 1):
        for basis in combinations([v for v in vecs if any(v)], r):
            span = set()
            for cs in product(range(q), repeat=r):
                span.add(tuple(sum(c * b[i] for c, b in zip(cs, basis)) % q for i in range(n)))
            if len(span) == q ** r:
                subs.add(frozenset(span))
    return subs


def flags(n, q):
    subs = subspaces(n, q)
    by_dim = {}
    for S in subs:
        d = 0
        while q ** d < len(S):
            d += 1
        by_dim.setdefault(d, []).append(S)
    chains = [[S] for S in by_dim.get(1, [])]
    for d in range(2, n):
        chains = [c + [S] for c in chains for S in by_dim[d] if c[-1] <= S]
    return chains if n > 1 else [[]]


def upper_uni(n, q):
    out = []
    pos = [(i, j) for i in range(n) for j in range(n) if i < j]
    for ent in product(range(q), repeat=len(pos)):
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for (i, j), x in zip(pos, ent):
            A[i][j] = x
        out.append(tuple(tuple(r) for r in A))
    return frozenset(out)


def upper_tri(G):
    n = len(G[0])
    return frozenset(A for A in G if all(A[i][j] == 0 for i in range(n) for j in range(n) if i > j))


for n, q in [(1, 3), (2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (4, 2)]:
    G = GL(n, q)
    formula = 1
    for i in range(n):
        formula *= q ** n - q ** i
    assert len(G) == formula, U
    rest = 1
    for j in range(1, n + 1):
        rest *= q ** j - 1
    assert formula == q ** (n * (n - 1) // 2) * rest and rest % q != 0, U
    Un = upper_uni(n, q)
    assert len(Un) == q ** (n * (n - 1) // 2) == p_part(len(G), q), U
    Bn = upper_tri(G)
    assert len(Bn) == (q - 1) ** n * q ** (n * (n - 1) // 2), U
    gens = [u for u in Un if sum(1 for i in range(n) for j in range(n) if u[i][j] != (1 if i == j else 0)) == 1] or [ident(n)]
    N = [g for g in G if all(mconj(g, u, q) in Un for u in gens)]
    assert set(N) == set(Bn), U
    nflags = 1
    for i in range(1, n + 1):
        nflags *= (q ** i - 1) // (q - 1)
    assert len(G) // len(Bn) == nflags, U
    if n > 1:
        assert len(flags(n, q)) == nflags, U
    if len(G) <= 12000:
        conjs = {frozenset(mconj(g, u, q) for u in Un) for g in G}
        assert len(conjs) == nflags, U
    assert nflags % q == 1 % q, U
    # Fix(U) is the line <e_1>
    vecs = list(product(range(q), repeat=n))
    fixU = [v for v in vecs if all(apply(u, v, q) == v for u in Un)]
    assert set(fixU) == {tuple([c] + [0] * (n - 1)) for c in range(q)}, U
    # the span of N_1 ... N_j v over strictly upper triangular N_i is V_{n-j}
    Nil = [tuple(tuple((u[i][j] - (1 if i == j else 0)) % q for j in range(n)) for i in range(n)) for u in Un]
    cur = set(vecs)
    for jj in range(1, n + 1):
        cur = {apply(Nm, v, q) for Nm in Nil for v in cur}
        span = set()
        for v in product(range(q), repeat=n):
            if all(v[i] == 0 for i in range(n - jj, n)):
                span.add(v)
        # cur is a spanning set; the vectors reached already form V_{n-j}
        assert cur == span, U
say(U, "orders of GL_n(F_q), U_n, B_n; N(U) = B; n_p = flags = conjugates of U, = 1 mod p; Fix(U); span chain; for (n,q) in 7 cases")
U = "grp.sylow.sylow-of-gl.proof-flag-stabiliser"
for n, q in [(2, 2), (2, 3), (3, 2), (2, 5)]:
    Un = upper_uni(n, q)
    fl = flags(n, q)
    fixed = [f for f in fl if all(frozenset(apply(u, v, q) for v in S) == S for u in Un for S in f)]
    assert len(fixed) == 1, U
    # every element of p-power order fixes a non-zero vector
    for g in GL(n, q):
        o = morder(g, q)
        if o > 1 and p_part(o, q) == o:
            assert any(apply(g, v, q) == v for v in product(range(q), repeat=n) if any(v)), U
for n, q in [(2, 2), (2, 3), (3, 2), (2, 5), (3, 3)]:
    G = GL(n, q)
    Un, Bn = upper_uni(n, q), upper_tri(G)
    fl = flags(n, q)
    nfl = 1
    for i in range(1, n + 1):
        nfl *= (q ** i - 1) // (q - 1)
    # Step 3: |G| = (number of flags) |B|, the flag count, |B|, and transitivity on flags
    assert len(fl) == nfl and len(G) == nfl * len(Bn), U
    assert len(Bn) == (q - 1) ** n * q ** (n * (n - 1) // 2), U
    std = tuple(frozenset(v for v in product(range(q), repeat=n) if all(v[t] == 0 for t in range(j, n)))
                for j in range(1, n))
    assert tuple(sorted(std, key=len)) in {tuple(sorted(f, key=len)) for f in map(tuple, fl)}, U
    def img_flag(g, f):
        return tuple(frozenset(apply(g, v, q) for v in S) for S in f)
    if len(G) <= 12000:
        assert {img_flag(g, std) for g in G} == {tuple(f) for f in fl}, U
        assert {g for g in G if img_flag(g, std) == std} == set(Bn), U
    # Step 4: every element of p-power order in B lies in U
    assert all(b in Un for b in Bn if p_part(morder(b, q), q) == morder(b, q)), U
    # Step 5: each conjugate of U fixes exactly one flag, and different conjugates fix different flags
    if len(G) <= 12000:
        seen = {}
        for g in G:
            P = frozenset(mconj(g, u, q) for u in Un)
            if P in seen:
                continue
            fx = [tuple(f) for f in fl if all(frozenset(apply(x, v, q) for v in S) == S for x in P for S in f)]
            assert fx == [img_flag(g, std)], U
            seen[P] = fx[0]
        assert len(seen) == nfl and len(set(seen.values())) == nfl, U
say(U, "U fixes exactly one complete flag; every p-element fixes a non-zero vector; |G| = flags x |B|; transitive on flags with stabiliser B; p-elements of B in U; each conjugate of U fixes one flag, bijectively")

# ======================================================================================
# grp.sylow.sylow-of-dihedral
# ======================================================================================
U = "grp.sylow.sylow-of-dihedral"


def dihedral(n):
    r = tuple((x + 1) % n for x in range(n))
    s = tuple((-x) % n for x in range(n))
    return r, s, closure([r, s], n)


for n in range(3, 41):
    r, s, D = dihedral(n)
    assert len(D) == 2 * n, U
    assert conj(s, r) == inv(r), U
    a, k = vp(n, 2), n // 2 ** vp(n, 2)

    def rp(i):
        x = tuple(range(n))
        for _ in range(i % n):
            x = mul(r, x)
        return x
    R = frozenset(rp(i) for i in range(n))
    refl = [mul(s, rp(i)) for i in range(n)]
    assert all(order(t) == 2 for t in refl), U
    # p = 2
    H = {}
    for j in range(k):
        Hj = frozenset([rp(k * t) for t in range(n // k)] + [mul(s, rp(m)) for m in range(n) if m % k == j])
        assert closure([rp(k), mul(s, rp(j))], n) == Hj and len(Hj) == 2 ** (a + 1), U
        H[j] = Hj
    assert len(set(H.values())) == k, U
    assert conjugates(D, H[0]) == set(H.values()), U
    for i in range(n):
        assert conj_set(rp(i), H[0]) == H[(-2 * i) % k], U
    # each reflection in exactly one
    for m in range(n):
        assert sum(1 for Hj in H.values() if mul(s, rp(m)) in Hj) == 1, U
    two_el = [g for g in D if p_part(order(g), 2) == order(g)]
    found = {closure([x, y], n) for x in two_el for y in two_el}
    found = {F for F in found if len(F) == 2 ** (a + 1)}
    assert found == set(H.values()), U
    for Hj in H.values():
        if a == 0:
            assert len(Hj) == 2, U
        elif a == 1:
            assert is_abelian(Hj) and all(order(x) <= 2 for x in Hj), U
        else:
            assert not is_abelian(Hj) and max(order(x) for x in Hj) == 2 ** a, U
    # odd p
    for p in set(f for f in range(3, n + 1, 2) if isprime(f) and n % f == 0):
        b = vp(n, p)
        P = frozenset(rp((n // p ** b) * t) for t in range(p ** b))
        assert closure([rp(n // p ** b)], n) == P and len(P) == p_part(2 * n, p), U
        pel = [g for g in D if order(g) > 1 and p_part(order(g), p) == order(g)]
        assert all(g in P for g in pel), U
        assert conj_set(s, P) == P and conj_set(r, P) == P, U
        assert max(order(x) for x in P) == len(P), U
    if n % 2 == 1:
        # must-cover: every Sylow subgroup is cyclic for odd n
        assert all(len(Hj) == 2 for Hj in H.values()), U
say(U, "n = 3..40: n_2 = k, the k subgroups <r^k, s r^j> of order 2^(a+1) and nothing else; odd p: unique cyclic normal; odd n all cyclic")
U = "grp.sylow.sylow-of-dihedral.proof-partition-the-reflections"
for n in range(3, 41):
    r, s, D = dihedral(n)
    a = vp(n, 2)
    # P cap R has order 2^a for every subgroup P of order 2^(a+1)
    R = closure([r], n)
    for x in [g for g in D if g not in R]:
        P = closure([y for y in R if p_part(order(y), 2) == order(y)] + [x], n)
        assert len(P) == 2 ** (a + 1) and len(P & R) == 2 ** a, U
say(U, "for every reflection t, the 2-elements of the rotations and t generate a subgroup of order 2^(a+1) meeting R in 2^a")

# ======================================================================================
# grp.sylow.eg-a5
# ======================================================================================
U = "grp.sylow.eg-a5"
A5 = alt(5)
assert len(A5) == 60, U
census = {}
for g in A5:
    census[order(g)] = census.get(order(g), 0) + 1
assert census == {1: 1, 2: 15, 3: 20, 5: 24}, U
V = frozenset(perm(c, 5) for c in [[], [(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)]])
assert closure(list(V), 5) == V, U
A4 = frozenset(g for g in A5 if g[4] == 4)
assert len(A4) == 12 and all(conj_set(g, V) == V for g in A4), U
NV = normaliser(A5, V)
assert frozenset(NV) == A4, U
c5 = perm([(1, 2, 3, 4, 5)], 5)
assert conj(c5, perm([(1, 2), (3, 4)], 5)) == perm([(2, 3), (4, 5)], 5), U
assert perm([(2, 3), (4, 5)], 5) not in V, U
syl2 = conjugates(A5, V)
assert len(syl2) == 5, U
assert all(len(X & Y) == 1 for X, Y in combinations(syl2, 2)), U
VY = set()
for Y in combinations(range(5), 4):
    a_, b_, c_, d_ = Y
    VY.add(frozenset([tuple(range(5)), perm([(a_, b_), (c_, d_)], 5, 0), perm([(a_, c_), (b_, d_)], 5, 0),
                      perm([(a_, d_), (b_, c_)], 5, 0)]))
assert syl2 == VY, U
allowed = [d for d in range(1, 16) if 15 % d == 0 and d % 2 == 1]
assert allowed == [1, 3, 5, 15], U
P3 = closure([perm([(1, 2, 3)], 5)], 5)
N3 = normaliser(A5, P3)
assert frozenset(N3) == closure([perm([(1, 2, 3)], 5), perm([(1, 2), (4, 5)], 5)], 5) and len(N3) == 6, U
assert len(conjugates(A5, P3)) == 10, U
P5 = closure([c5], 5)
N5 = normaliser(A5, P5)
assert frozenset(N5) == closure([c5, perm([(2, 5), (3, 4)], 5)], 5) and len(N5) == 10, U
assert conj(perm([(2, 5), (3, 4)], 5), c5) == inv(c5), U
assert len(conjugates(A5, P5)) == 6, U
assert 1 + 5 * 3 + 10 * 2 + 6 * 4 == 60, U
say(U, "census 15/20/24; N(V) = A_4, (12345) moves V; n_2 = 5, n_3 = 10, n_5 = 6; normalisers 12, 6, 10; 1+15+20+24 = 60")

# ======================================================================================
# grp.sylow.eg-gl2-f3
# ======================================================================================
U = "grp.sylow.eg-gl2-f3"
assert 48 == 16 * 3, U
line_index = {L: i for i, L in enumerate(lines3)}


def on_lines(g):
    return tuple(line_index[frozenset(apply(g, v, 3) for v in L)] for L in lines3)


img = {on_lines(g) for g in G23}
assert len(img) == 24, U
kernel = [g for g in G23 if on_lines(g) == (0, 1, 2, 3)]
assert set(kernel) == {ident(2), ((2, 0), (0, 2))}, U
# the splitting {L1, L2 | L3, L4} with L1 = <e1>, L2 = <e2>, L3 = <e1 + e2>, L4 = <e1 + 2 e2>
Le = {'1': frozenset([(0, 0), (1, 0), (2, 0)]), '2': frozenset([(0, 0), (0, 1), (0, 2)]),
      '3': frozenset([(0, 0), (1, 1), (2, 2)]), '4': frozenset([(0, 0), (1, 2), (2, 1)])}
split = frozenset([frozenset([Le['1'], Le['2']]), frozenset([Le['3'], Le['4']])])


def g_on_line(g, L):
    return frozenset(apply(g, v, 3) for v in L)


S2 = frozenset(g for g in G23 if frozenset(frozenset(g_on_line(g, L) for L in pr) for pr in split) == split)
assert len(S2) == 16, U
mono = frozenset(((a, 0), (0, d)) for a in (1, 2) for d in (1, 2)) | frozenset(((0, b), (c, 0)) for b in (1, 2) for c in (1, 2))
assert len(mono) == 8 and mono <= S2, U
w = ((1, 1), (1, 2))
assert w in S2 and det(w, 3) != 0, U
assert g_on_line(w, Le['1']) == Le['3'] and g_on_line(w, Le['2']) == Le['4'], U
assert mclosure(list(mono) + [w], 3) == S2, U
assert S2 == mono | frozenset(mmul(m, w, 3) for m in mono), U
# all subgroups of order 16: closures of pairs of 2-elements
el2 = [g for g in G23 if morder(g, 3) in (1, 2, 4, 8)]
subs16 = {mclosure([x, y], 3) for x in el2 for y in el2}
subs16 = {H for H in subs16 if len(H) == 16}
assert len(subs16) == 3 and S2 in subs16, U
assert all(((2, 0), (0, 2)) in H for H in subs16), U
NS2 = [g for g in G23 if frozenset(mconj(g, h, 3) for h in S2) == S2]
assert len(NS2) == 16, U
g8 = [g for g in S2 if morder(g, 3) == 8]
assert g8, U
gg = ((0, 1), (1, 1))
assert morder(gg, 3) == 8, U
# structure of S2: element of order 8, centre {+-I}, five involutions, relation h g h^-1 = g^3
Zs = [z for z in S2 if all(mmul(z, h, 3) == mmul(h, z, 3) for h in S2)]
assert set(Zs) == {ident(2), ((2, 0), (0, 2))}, U
assert sum(1 for g in S2 if morder(g, 3) == 2) == 5, U
x8 = g8[0]
assert any(morder(h, 3) == 2 and mconj(h, x8, 3) == mmul(mmul(x8, x8, 3), x8, 3) for h in S2), U
assert any(mmul(h, h, 3) == ident(2) and h not in mclosure([x8], 3) and
           mconj(h, x8, 3) == mmul(mmul(x8, x8, 3), x8, 3) for h in S2), U
# sympy cross-check with GL_2(F_3) as permutations of the 8 non-zero vectors
nz = [v for v in product(range(3), repeat=2) if any(v)]
xx = ((1, 1), (2, 1))
hh = ((1, 0), (0, 2))
assert xx in S2 and morder(xx, 3) == 8 and hh in S2, U
assert mconj(hh, xx, 3) == mmul(mmul(xx, xx, 3), xx, 3), U
assert mclosure([xx, hh], 3) == S2, U
assert apply(xx, (1, 0), 3) == (1, 2) and apply(xx, (0, 1), 3) == (1, 1), U
assert sum(1 for g in dihedral(8)[2] if order(g) == 2) == 9, U
pg = PermutationGroup([Permutation([nz.index(apply(g, v, 3)) for v in nz]) for g in [gg, w, ((1, 1), (0, 1))]])
assert pg.order() == 48 and pg.sylow_subgroup(2).order() == 16 and pg.sylow_subgroup(3).order() == 3, U
say(U, "action on 4 lines: kernel {+-I}, image of order 24; three subgroups of order 16, splitting stabilisers, self-normalising; element of order 8, centre {+-I}, 5 involutions, h g h^-1 = g^3")

# ======================================================================================
# false statements
# ======================================================================================
U = "grp.sylow.false-unitriangular-for-other-primes"
assert len(Ustd) == 3 and 48 % 16 == 0 and (48 // 16) % 2 == 1, U
B23 = upper_tri(G23)
assert len(B23) == 12, U
assert not any(H <= B23 for H in subs16), U
G22 = GL(2, 2)
assert len(G22) == 6 and len(upper_uni(2, 2)) == 2, U
assert any(morder(g, 2) == 3 for g in G22), U
G13 = GL(1, 3)
assert len(G13) == 2 and len(upper_uni(1, 3)) == 1, U
say(U, "GL_2(F_3): U of order 3, Sylow 2 of order 16 not in B; GL_2(F_2): U order 2, element of order 3; GL_1(F_3)")

U = "grp.sylow.false-sylow-2-of-sn-is-dihedral"
for n, expected in [(4, 8), (5, 8), (6, 16), (7, 16), (8, 128)]:
    assert p_part(factorial(n), 2) == expected, U
P4 = Wcache[(2, 2)]
assert len(P4) == 8 and not is_abelian(P4) and max(order(x) for x in P4) == 4, U
P6 = closure([tuple(list(g) + [4, 5]) for g in P4] + [perm([(5, 6)], 6)], 6)
assert len(P6) == 16, U
assert max(order(x) for x in P6) == 4, U
assert len(centre(list(P6))) == 4, U
assert max(order(x) for x in sym(6)) == 6 and not any(order(x) == 8 for x in sym(6)), U
assert not any(order(x) == 8 for x in sym(7)), U
# D_8 (order 16) has an element of order 8 and centre of order 2
r8, s8, D8 = dihedral(8)
assert len(D8) == 16 and max(order(x) for x in D8) == 8 and len(centre(list(D8))) == 2, U
assert max(order(x) for x in Wcache[(2, 3)]) == 8, U
assert max(order(x) for x in sym(8)) == 15, U
for n in [4, 5]:
    e = vp_fact(n, 2)
    assert e == 3 and 2 ** (e - 1) <= n, U
for n in range(6, 3000):
    e = vp_fact(n, 2)
    r = n.bit_length() - 1
    assert 2 ** r <= n < 2 ** (r + 1) and r >= 2, U
    assert e >= 2 ** r - 1 == vp_fact(2 ** r, 2) and e >= 3, U
    if r >= 3:
        assert 2 ** r >= r + 3 and e - 1 >= r + 1, U
    else:
        assert n in (6, 7) and e == 4, U
    assert 2 ** (e - 1) > n, U
    # "Where the argument fails": two blocks with >= 2 points (4 and 2 for n = 6, 7) or a block 2^r, r >= 3 (n >= 8)
    d = digits(n, 2)
    if n in (6, 7):
        assert d[1] == 1 and d[2] == 1 and len(d) == 3, U
    else:
        assert n >= 8 and r >= 3 and d[r] == 1, U
for n in (4, 5):
    d = digits(n, 2)
    assert sum(d[1:]) == 1 and len(d) == 3, U  # only one block with >= 2 points, two levels
# an element of 2-power order in S_n has order equal to its longest cycle, at most n (n <= 8)
for n in range(2, 9):
    for g in sym(n):
        o = order(g)
        if p_part(o, 2) == o:
            assert o == max(len(c) for c in cycles_of(g)) <= n, U
say(U, "S_4, S_5: D_4; S_6: order 16, exponent 4, centre of order 4, no element of order 8, unlike D_8; S_8: 128 > 2*8; 6 <= n < 3000: 2^(e-1) > n and the blocks are 4 + 2 or include 2^r, r >= 3")

U = "grp.sylow.false-disjoint-cycles-give-sylow-of-sn"
E = closure([perm([(1, 2)], 4), perm([(3, 4)], 4)], 4)
assert len(E) == 4 and p_part(24, 2) == 8, U
for p in [2, 3, 5]:
    assert vp_fact(p * p, p) == p + 1, U
    for n in range(1, p * p):
        assert vp_fact(n, p) == n // p, U
say(U, "<(12),(34)> has order 4 < 8; p-part of (p^2)! is p^(p+1); below p^2 it is p^(n//p)")

U = "grp.sylow.false-n-cycle-count-for-composite-n"
from sympy import totient
for n in range(2, 13):
    G = None
    cnt = factorial(n - 1) // int(totient(n))
    if n <= 7:
        Sn = sym(n)
        ncyc = [g for g in Sn if len(cycles_of(g)) == 1]
        assert len(ncyc) == factorial(n - 1), U
        assert len({closure([g], n) for g in ncyc}) == cnt, U
    if isprime(n):
        assert cnt % n == 1 % n, U
    else:
        assert cnt % n != 1, U
assert factorial(3) // 2 == 3 and factorial(5) // 2 == 60, U
say(U, "number of subgroups generated by n-cycles is (n-1)!/phi(n); = 1 mod n for prime n <= 12, not for composite (n=4: 3, n=6: 60)")

# ======================================================================================
# exercises
# ======================================================================================
U = "x.grp.sylow.sylow-in-concrete-groups.01"
f10 = factorial(10)
assert f10 == 2 ** 8 * 3 ** 4 * 5 ** 2 * 7, U
assert digits(10, 2) == [0, 1, 0, 1] and digits(10, 3) == [1, 0, 1] and digits(10, 5) == [0, 2], U
assert len(Wcache[(2, 3)]) * 2 == 256 and len(Wcache[(3, 2)]) == 81, U
assert vp_fact(100, 2) == 97 and vp_fact(100, 3) == 48, U
say(U, "10! = 2^8 3^4 5^2 7; digits; W_3 x C_2 of order 256, W_2 (p=3) of order 81; 2^97 and 3^48 in 100!")

U = "x.grp.sylow.sylow-in-concrete-groups.02"
S5 = sym(5)
P = closure([tuple(list(g) + [4]) for g in Wcache[(2, 2)]], 5)
assert len(P) == 8 and len(conjugates(S5, P)) == 15, U
assert len(conjugates(S5, closure([perm([(1, 2, 3)], 5)], 5))) == 10, U
assert len(conjugates(S5, closure([c5], 5))) == 6, U
assert len(normaliser(S5, P)) == 8, U
assert len(normaliser(S5, closure([c5], 5))) == 20, U
assert len(normaliser(S5, closure([perm([(1, 2, 3)], 5)], 5))) == 12, U
assert len([g for g in S5 if order(g) == 5]) == 24 and len([g for g in S5 if order(g) == 3]) == 20, U
assert [x for x in range(5) if all(g[x] == x for g in P)] == [4], U
say(U, "S_5: n_2 = 15, n_3 = 10, n_5 = 6; Sylow 2 self-normalising")

U = "x.grp.sylow.sylow-in-concrete-groups.03"
assert factorial(5) == 120 and 120 % 7 == 1 and factorial(6) % 7 == 6, U
assert 5040 // 42 == 120 and 7 * 6 == 42, U
c7 = tuple((x + 1) % 7 for x in range(7))
S7 = sym(7)
N7 = normaliser(S7, closure([c7], 7))
assert len(N7) == 42, U
assert len([g for g in S7 if len(cycles_of(g)) == 1]) == 720, U
say(U, "n_7(S_7) = 120 = 1 mod 7, normaliser of order 42, 720 seven-cycles, 6! = -1 mod 7")

U = "x.grp.sylow.sylow-in-concrete-groups.04"
G32 = GL(3, 2)
assert len(G32) == 168 == 8 * 21, U
assert upper_tri(G32) == upper_uni(3, 2), U
assert len(flags(3, 2)) == 21, U
planes = [S for S in subspaces(3, 2) if len(S) == 4]
assert len([S for S in subspaces(3, 2) if len(S) == 2]) == 7, U
assert len(planes) == 7 and all(sum(1 for f in flags(3, 2) if f[1] == Pl) == 3 for Pl in planes), U
assert len({frozenset(mconj(g, u, 2) for u in upper_uni(3, 2)) for g in G32}) == 21, U
say(U, "GL_3(F_2): order 168, B = U, 21 flags (7 lines x 3 planes), 21 conjugates of U")

U = "x.grp.sylow.sylow-in-concrete-groups.05"
r12, s12, D12 = dihedral(12)
two12 = [g for g in D12 if p_part(order(g), 2) == order(g)]
syl12 = {F for F in {closure([x, y], 12) for x in two12 for y in two12} if len(F) == 8}
assert len(syl12) == 3, U
assert vp(12, 2) == 2 and 12 // 4 == 3, U
for n in range(3, 41):
    k = n // 2 ** vp(n, 2)
    assert k % 2 == 1, U
say(U, "D_12: a = 2, k = 3 (checked in the dihedral block above); odd parts")

U = "x.grp.sylow.sylow-in-concrete-groups.06"
for n in range(2, 12):
    for p in [2, 3]:
        abel = SymmetricGroup(n).sylow_subgroup(p).is_abelian
        assert abel == (n < p * p), U
say(U, "Sylow p-subgroup of S_n abelian iff n < p^2, p = 2, 3, n < 12: least non-abelian n = 4 (p=2), 9 (p=3)")

U = "x.grp.sylow.sylow-in-concrete-groups.08"
lower = ((1, 0), (1, 1))
assert morder(lower, 3) == 3 and lower not in Ustd, U
Nlow = mmul(((0, 0), (1, 0)), ((0, 0), (1, 0)), 3)
assert Nlow == ((0, 0), (0, 0)), U
assert len(G23) == 48 and len(Ustd) == 3 and len(subs3) == 4, U
say(U, "lower unitriangular matrix of order 3 outside U; its g - 1 squares to 0")

U = "x.grp.sylow.sylow-in-concrete-groups.09"
for p in [2, 3, 5, 7]:
    for n in range(0, 400):
        d = digits(n, p)
        lhs = sum(n // p ** i for i in range(1, 12))
        assert lhs == sum(a * sum(p ** t for t in range(j)) for j, a in enumerate(d)), U
        assert (p - 1) * lhs == n - sum(d), U
say(U, "sum floor(n/p^i) = sum a_j (1 + ... + p^(j-1)); (p-1) times it = n - s_p(n), n < 400")

U = "x.grp.sylow.sylow-in-concrete-groups.10"
assert order(perm([(1, 2), (3, 4, 5)], 6)) == 6, U
assert set(census) == {1, 2, 3, 5}, U
m6 = ((2, 2), (0, 2))
assert m6 == tuple(tuple((-x) % 3 for x in row) for row in ((1, 1), (0, 1))) and morder(m6, 3) == 6, U
u10 = ((1, 1), (0, 1))
pw = {ident(2), u10, mmul(u10, u10, 3)}
x10 = ident(2)
for m in range(1, 13):
    x10 = mmul(x10, u10, 3)
    assert x10 in pw, U
assert morder(((2, 0), (0, 2)), 3) == 2 and ((2, 0), (0, 2)) not in pw, U
for g in G23:
    if morder(g, 3) == 3:
        assert morder(tuple(tuple((-x) % 3 for x in row) for row in g), 3) == 6, U
say(U, "(12)(345) has order 6; A_5 has only prime-power orders; -[[1,1],[0,1]] has order 6 in GL_2(F_3); u^m in {I,u,u^2}, not -I; -g has order 6 for every g of order 3")

U = "x.grp.sylow.sylow-in-concrete-groups.11"
for p, n in [(3, 6), (3, 8), (5, 10), (5, 24), (2, 3)]:
    gens = [tuple(list(range(i * p)) + [(i * p + (x + 1) % p) for x in range(p)] + list(range((i + 1) * p, n)))
            for i in range(n // p)]
    E = closure(gens, n)
    assert len(E) == p ** (n // p) == p_part(factorial(n), p), U
    assert all(mul(x, y) == mul(y, x) for x in gens for y in gens), U
assert not is_abelian(Wcache[(3, 2)]) and not is_abelian(Wcache[(2, 2)]), U
say(U, "for n < p^2 the disjoint p-cycles generate a subgroup of the full order; W_2 non-abelian for p = 2, 3")

U = "x.grp.sylow.sylow-in-concrete-groups.13"
A6 = alt(6)
assert len(A6) == 360 == 8 * 45, U
Q = P6 & frozenset(A6)
assert len(Q) == 8 and not is_abelian(Q), U
assert sum(1 for x in Q if order(x) == 2) == 5 and max(order(x) for x in Q) == 4, U
assert len(conjugates(A6, Q)) == 45, U
listedQ = {perm(c, 6) for c in [[], [(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)], [(1, 2), (5, 6)],
                                 [(3, 4), (5, 6)], [(1, 3, 2, 4), (5, 6)], [(1, 4, 2, 3), (5, 6)]]}
assert Q == listedQ, U
listedP4 = {perm(c, 4) for c in [[], [(1, 2)], [(3, 4)], [(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)],
                                  [(1, 3, 2, 4)], [(1, 4, 2, 3)]]}
assert listedP4 == Wcache[(2, 2)], U
Y6 = [g for g in A6 if set(g[:4]) == {0, 1, 2, 3}]
assert len(Y6) == 24, U
assert len(normaliser(A6, Q)) == 8, U
say(U, "A_6: Sylow 2 = P6 cap A_6 of order 8, non-abelian with 5 involutions (D_4), n_2 = 45, self-normalising")

U = "x.grp.sylow.sylow-in-concrete-groups.14"
SL23 = [g for g in G23 if det(g, 3) == 1]
assert len(SL23) == 24, U
i_ = ((0, 2), (1, 0))
j_ = ((1, 1), (1, 2))
k_ = mmul(i_, j_, 3)
Q8 = mclosure([i_, j_], 3)
mI = ((2, 0), (0, 2))
assert len(Q8) == 8 and all(det(x, 3) == 1 for x in Q8), U
assert k_ == ((2, 1), (1, 1)) and det(i_, 3) == 1 and det(j_, 3) == 1, U
assert mmul(i_, i_, 3) == mI and mmul(j_, j_, 3) == mI and mmul(k_, k_, 3) == mI, U
assert mmul(j_, i_, 3) == mmul(mI, k_, 3), U
assert sum(1 for x in Q8 if morder(x, 3) == 2) == 1, U
assert all(frozenset(mconj(g, x, 3) for x in Q8) == Q8 for g in SL23), U
assert Q8 == S2 & frozenset(SL23), U
assert sum(1 for g in SL23 if morder(g, 3) == 3) == 8 and sum(1 for g in SL23 if morder(g, 3) == 6) == 8, U
assert frozenset(g for g in SL23 if morder(g, 3) in (1, 2, 4)) == Q8, U
o3 = [g for g in G23 if morder(g, 3) == 3]
neg = [tuple(tuple((-x) % 3 for x in row) for row in g) for g in o3]
sixteen = set(o3) | set(neg)
assert len(o3) == 8 and len(sixteen) == 16 and sixteen <= set(SL23), U
assert all(det(g, 3) == 1 for g in o3) and all(morder(g, 3) == 6 for g in neg), U
assert frozenset(SL23) - sixteen == Q8 and len(Q8) == 8, U
say(U, "i, j in SL_2(F_3): i^2 = j^2 = k^2 = -I, ji = -k, one involution; Q_8 normal in SL_2(F_3), = S2 cap SL_2")

U = "x.grp.sylow.sylow-in-concrete-groups.16"
for p in [2, 3, 5]:
    W2 = Wcache[(p, 2)] if (p, 2) in Wcache else W(p, 2)
    cnt = {}
    for g in W2:
        cnt[order(g)] = cnt.get(order(g), 0) + 1
    assert cnt.get(p * p, 0) == (p - 1) ** 2 * p ** (p - 1), U
    assert cnt.get(p, 0) == (p ** p - 1) + (p - 1) * p ** (p - 1), U
    assert set(cnt) <= {1, p, p * p}, U
say(U, "W_2 has (p-1)^2 p^(p-1) elements of order p^2 and p^p - 1 + (p-1)p^(p-1) of order p, p = 2, 3, 5")

U = "x.grp.sylow.sylow-in-concrete-groups.17"
table = {}
for n in range(2, 9):
    Sn = sym(n)
    d2 = digits(n, 2)
    Pn = None
    pts, gens = 0, []
    for j, a in enumerate(d2):
        if a:
            if j > 0:
                for g in W_block_gens(2, j):
                    gens.append(tuple(list(range(pts)) + [pts + x for x in g] + list(range(pts + 2 ** j, n))))
            pts += 2 ** j
    Pn = closure(gens, n) if gens else frozenset([tuple(range(n))])
    assert len(Pn) == p_part(factorial(n), 2), U
    gl = list(gens) if gens else [tuple(range(n))]
    Nn = [g for g in Sn if all(conj(g, h) in Pn for h in gl)]
    assert len(Nn) == len(Pn), U
    table[n] = factorial(n) // len(Nn)
assert table == {2: 1, 3: 3, 4: 3, 5: 15, 6: 45, 7: 315, 8: 315}, U
# (a), S_6: P = W x <(5 6)> (P6, built above) has orbits {1,2,3,4} and {5,6}; W contains (1 3 2 4)
assert len(P6) == 16 and perm([(1, 3, 2, 4)], 4) in Wcache[(2, 2)], U
assert {frozenset(g[x] for g in P6) for x in range(6)} == {frozenset({0, 1, 2, 3}), frozenset({4, 5})}, U
assert len(normaliser(sym(6), P6)) == 16, U
for p in [3, 5, 7]:
    for n in range(p, 8):
        Sn = sym(n)
        cyc = [tuple(list(range(i * p)) + [(i * p + (x + 1) % p) for x in range(p)] + list(range((i + 1) * p, n)))
               for i in range(n // p)]
        Pn = closure(cyc, n)
        assert len(Pn) == p_part(factorial(n), p), U
        # the map multiplying each block coordinate by a generator a of (Z/p)^* normalises Pn
        a = 2 if p != 7 else 3
        m = tuple(list((i * p + (a * x) % p) for i in range(n // p) for x in range(p)) + list(range((n // p) * p, n)))
        assert all(conj(m, h) in Pn for h in cyc) and m not in Pn and order(m) == p - 1, U
for p, k in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 2)]:
    Wk = Wcache[(p, k)] if (p, k) in Wcache else W(p, k)
    n = p ** k
    for x in range(n):
        stab = [g for g in Wk if g[x] == x]
        orbs = {frozenset(g[y] for g in stab) for y in range(n)}
        dx = digit_tuple(x, p, k)
        expect = {frozenset([x])}
        for i in range(1, k + 1):
            for val in range(p):
                if val != dx[i - 1]:
                    expect.add(frozenset(y for y in range(n) if digit_tuple(y, p, k)[:i] == dx[:i - 1] + (val,)))
        assert orbs == expect, U
        sizes = sorted(len(o) for o in orbs)
        if p == 2:
            assert sizes == sorted([1] + [2 ** (k - i) for i in range(1, k + 1)]), U
        else:
            assert sizes == sorted([1] + [p ** (k - i) for i in range(1, k + 1) for _ in range(p - 1)]), U
    # W_k is transitive on its points
    assert {g[0] for g in Wk} == set(range(n)), U
say(U, "point stabilisers in W_k (p = 2, k <= 4; p = 3, k = 2) have the orbits O_i(x); S_6: P has orbits 1234 | 56; p = 2, n = 2..8: Sylow self-normalising, n_2 = 1,3,3,15,45,315,315; odd p <= 7: multiplication map normalises and lies outside")

U = "x.grp.sylow.sylow-in-concrete-groups.18"


def carries(m, l, p):
    c, out = 0, 0
    while m or l or c:
        s = m % p + l % p + c
        c = 1 if s >= p else 0
        out += c
        m //= p
        l //= p
    return out


for p in [2, 3, 5]:
    for n in range(0, 41):
        for m in range(0, n + 1):
            l = n - m
            v = vp(comb(n, m), p) if comb(n, m) else 0
            assert v == carries(m, l, p), U
            assert v == (sum(digits(m, p)) + sum(digits(l, p)) - sum(digits(n, p))) // (p - 1), U
            assert (vp_fact(m, p) + vp_fact(l, p) == vp_fact(n, p)) == (comb(n, m) % p != 0), U
assert [m for m in range(1, 6) if comb(6, m) % 2] == [2, 4], U
say(U, "v_p(C(n,m)) = carries = digit-sum formula; S_m x S_l contains a Sylow p iff p does not divide C(n,m), n <= 40")

U = "x.grp.sylow.sylow-in-concrete-groups.19"
for n, q in [(2, 3), (2, 5), (3, 3)]:
    G = GL(n, q)
    assert len(upper_tri(G)) > len(upper_uni(n, q)), U
assert all(len(X & Y) == 1 for X, Y in combinations(list(PL.values()), 2)), U
for n, q in [(2, 2), (3, 2), (4, 2)]:
    assert upper_tri(GL(n, q)) == upper_uni(n, q), U
for p in [2, 3, 5, 7, 11]:
    for n in range(1, 8):
        f = 1
        for i in range(1, n + 1):
            f *= (p ** i - 1) // (p - 1)
        assert f % p == 1 % p, U
say(U, "B = U exactly for q = 2 in the cases tried; number of flags = 1 mod p for p <= 11, n <= 7")

print("all checks passed")
