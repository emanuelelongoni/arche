"""Checks of the concrete claims in 04-normalisers-and-inheritance.md.

Run from the cluster directory: python3 checks/normalisers_and_inheritance.py
Plain Python; sympy is used only to cross-check the orders of a few groups.

A permutation of n points is a tuple t with t[i] the image of i. Points are numbered from 0 here
and from 1 in the lesson; cyc1 takes cycles written with the lesson's numbering. The product
mul(a, b) applies b first and a last, as in the lesson. A Sylow p-subgroup is found as a subgroup
of the full p-power order (formulation B, which the lesson on conjugacy and counting shows to agree
with formulation A); all subgroups of a group are listed by closing the trivial subgroup under
"add one more element", which reaches every subgroup. A quotient G/N is realised faithfully as the
group of permutations of the left cosets of N.
"""
from sympy.combinatorics import AlternatingGroup, SymmetricGroup


def done(unit):
    print("ok", unit)


# --- permutations as tuples ---------------------------------------------------------
def cyc1(cycles, n):
    """The permutation of n points with the given cycles, written with points 1..n."""
    t = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            t[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(t)


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    t = [0] * len(a)
    for i, x in enumerate(a):
        t[x] = i
    return tuple(t)


def conj(g, h):
    """g h g^{-1}."""
    return mul(mul(g, h), inv(g))


def ident(n):
    return tuple(range(n))


def closure(gens, n):
    seen, frontier = {ident(n)}, [ident(n)]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return frozenset(seen)


def order(a):
    e, k, x = ident(len(a)), 1, a
    while x != e:
        x, k = mul(x, a), k + 1
    return k


def degree(G):
    return len(next(iter(G)))


_GENS = {}


def gens_of(H):
    """A small generating set of H."""
    if H not in _GENS:
        n, gens, cur = degree(H), [], frozenset({ident(degree(H))})
        for x in sorted(H, key=lambda h: (-order(h), h)):
            if cur == H:
                break
            if x not in cur:
                gens.append(x)
                cur = closure(gens, n)
        _GENS[H] = gens
    return _GENS[H]


_SUBS = {}


def subgroups(G):
    """Every subgroup of G."""
    if G not in _SUBS:
        n = degree(G)
        triv = frozenset({ident(n)})
        subs, frontier = {triv}, [triv]
        while frontier:
            H = frontier.pop()
            for x in G:
                if x not in H:
                    K = closure(gens_of(H) + [x], n)
                    if K not in subs:
                        subs.add(K)
                        frontier.append(K)
        _SUBS[G] = subs
    return _SUBS[G]


def p_part(k, p):
    q = 1
    while k % (q * p) == 0:
        q *= p
    return q


def prime_divisors(k):
    return [p for p in range(2, k + 1) if k % p == 0 and all(p % d for d in range(2, p))]


def sylow(G, p):
    """Syl_p(G), as the subgroups of the full p-power order; inside a subgroup H, pass H as G."""
    if len(G) == 1 or p_part(len(G), p) == 1:
        return [frozenset({ident(degree(G))})]
    full = p_part(len(G), p)
    return [H for H in subgroups(G) if len(H) == full]


def sylow_in(G, H, p):
    """Syl_p(H) for a subgroup H of G, taken from the subgroup list of G."""
    full = p_part(len(H), p)
    return [K for K in subgroups(G) if K <= H and len(K) == full]


def normaliser(G, H):
    return frozenset(g for g in G if frozenset(conj(g, h) for h in H) == H)


def is_normal(G, H):
    return all(conj(g, h) in H for g in gens_of(G) for h in H)


def product_set(A, B):
    return frozenset(mul(a, b) for a in A for b in B)


def quotient(G, N):
    """G/N, realised as the permutations of the left cosets of N; returns (image group, map)."""
    cosets, seen = [], set()
    for g in sorted(G):
        if g not in seen:
            c = frozenset(mul(g, x) for x in N)
            cosets.append(c)
            seen |= c
    where = {x: i for i, c in enumerate(cosets) for x in c}
    reps = [next(iter(c)) for c in cosets]

    def image(g):
        return tuple(where[mul(g, r)] for r in reps)

    Q = closure([image(g) for g in gens_of(G)], len(cosets))
    assert len(Q) * len(N) == len(G)
    return Q, image


def direct_product(G, H):
    a, b = degree(G), degree(H)
    gens = [g + tuple(range(a, a + b)) for g in gens_of(G)]
    gens += [tuple(range(a)) + tuple(x + a for x in h) for h in gens_of(H)]
    return closure(gens, a + b)


def embed_pair(g, h):
    return g + tuple(x + len(g) for x in h)


def sym(n):
    return closure([cyc1([tuple(range(1, n + 1))], n), cyc1([(1, 2)], n)], n) if n > 1 else frozenset({(0,)})


def alt(n):
    return frozenset(g for g in sym(n) if sign(g) == 1)


def sign(g):
    s, seen = 1, set()
    for i in range(len(g)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = g[j], length + 1
        if length % 2 == 0:
            s = -s
    return s


def dihedral(n):
    """D_n, of order 2n, on the n corners 0..n-1: r = i -> i + 1, s = i -> -i."""
    return closure([rot(n), refl(n)], n)


def rot(n):
    return tuple((i + 1) % n for i in range(n))


def refl(n):
    return tuple((-i) % n for i in range(n))


def power(a, k):
    x = ident(len(a))
    for _ in range(k):
        x = mul(a, x)
    return x


def cyclic(n):
    return closure([rot(n)], n)


def affine(q):
    """The maps x -> ax + b of Z/q, a a unit; the Frobenius group of order 20 when q = 5."""
    return closure([tuple((x + 1) % q for x in range(q))] + [tuple((a * x) % q for x in range(q)) for a in range(2, q)], q)


def sl2_f3():
    vecs = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]

    def mat(m):
        return tuple(vecs.index(((m[0] * v[0] + m[1] * v[1]) % 3, (m[2] * v[0] + m[3] * v[1]) % 3)) for v in vecs)

    return closure([mat((1, 1, 0, 1)), mat((1, 0, 1, 1))], 8)


def n_p(G, p):
    return len(sylow(G, p))


S3, A4, S4, A5, S5 = sym(3), alt(4), sym(4), alt(5), sym(5)
V4 = frozenset({ident(4), cyc1([(1, 2), (3, 4)], 4), cyc1([(1, 3), (2, 4)], 4), cyc1([(1, 4), (2, 3)], 4)})
assert len(S3) == 6 and len(A4) == 12 and len(S4) == 24 and len(A5) == 60 and len(S5) == 120
assert len(S4) == SymmetricGroup(4).order() and len(A5) == AlternatingGroup(5).order()
assert is_normal(S4, V4) and is_normal(S4, A4)

# The test family: groups on which general statements are tried, with every normal subgroup.
FAMILY = {
    "S3": S3, "D4": dihedral(4), "D5": dihedral(5), "D6": dihedral(6), "A4": A4, "C6": cyclic(6),
    "S4": S4, "A4xC2": direct_product(A4, cyclic(2)), "S3xC3": direct_product(S3, cyclic(3)),
    "S3xS3": direct_product(S3, S3), "F20": affine(5), "SL2(F3)": sl2_f3(), "D10": dihedral(10),
    "A5": A5,
}
assert [len(G) for G in FAMILY.values()] == [6, 8, 10, 12, 12, 6, 24, 24, 18, 36, 20, 24, 20, 60]

# --- grp.sylow.pair-frattini-in-s4-and-d6 ---------------------------------------------
P = closure([cyc1([(1, 2, 3)], 4)], 4)
NP = normaliser(S4, P)
assert len(P) == 3 and P in sylow(A4, 3) and len(sylow(A4, 3)) == 4
assert NP == frozenset(g for g in S4 if g[3] == 3) and len(NP) == 6              # Sym{1,2,3}, fixing 4
assert normaliser(A4, P) == P and A4 & NP == P
assert product_set(A4, NP) == S4 and len(A4) * len(NP) // len(A4 & NP) == 24
assert {conj(g, h) for g in S4 for h in [cyc1([(1, 2, 3)], 4)]} >= {cyc1([(1, 2, 4)], 4)}
assert {frozenset(conj(g, x) for x in P) for g in S4} == set(sylow(A4, 3))
assert {frozenset(conj(g, x) for x in P) for g in A4} == set(sylow(A4, 3))
assert len(S4) // len(NP) == 4
D6 = dihedral(6)
r, s = rot(6), refl(6)
C6 = closure([r], 6)
P2 = closure([power(r, 2)], 6)
assert len(D6) == 12 and len(C6) == 6 and len(P2) == 3
assert sylow_in(D6, C6, 3) == [P2] and n_p(D6, 3) == 1
assert normaliser(D6, P2) == D6 and conj(s, power(r, 2)) == power(r, 4)
assert s[0] == 0 and s[3] == 3                                              # s fixes two opposite corners
assert is_normal(S4, A4) and len(S4) // len(A4) == 2                       # pair: A_4 normal of index 2
assert all(all(x == ident(4) or order(x) == 3 for x in T) for T in sylow(A4, 3))  # e and two 3-cycles
assert frozenset(conj(cyc1([(3, 4)], 4), x) for x in P) == closure([cyc1([(1, 2, 4)], 4)], 4)
assert conj(s, r) == inv(r) and is_normal(D6, C6) and len(D6) // len(C6) == 2  # pair: s r s^-1 = r^-1
assert [K for K in subgroups(C6) if len(K) == 3] == [P2] and len(D6) // len(normaliser(D6, P2)) == 1
done("grp.sylow.pair-frattini-in-s4-and-d6")

# --- general statements, tried on the family (instances only) -------------------------
for name, G in FAMILY.items():
    subs = subgroups(G)
    normals = [N for N in subs if is_normal(G, N)]
    for p in prime_divisors(len(G)):
        sylG = sylow(G, p)
        S = sylG[0]
        M = normaliser(G, S)
        # grp.sylow.normaliser-self-normalising: N(N(S)) = N(S); every H >= N(S) is self-normalising
        assert normaliser(G, M) == M, name
        for H in subs:
            if M <= H:
                assert normaliser(G, H) == H, name
                # x.grp.sylow.normalisers-and-inheritance.14: [G:H] = 1 mod p
                assert (len(G) // len(H)) % p == 1, name
        # grp.sylow.self-normalising-sylow
        assert (M == S) == (len(sylG) == len(G) // len(S)), name
        assert all((normaliser(G, T) == T) == (M == S) for T in sylG), name
        # grp.sylow.sylow-of-subgroup: H cap P' for P' containing Q; n_p(H) <= n_p(G)
        # (this is also grp.sylow.sylow-of-normal-subgroup (b) with any subgroup in place of N)
        for H in subs:
            sylH = sylow_in(G, H, p)
            assert len(sylH) <= len(sylG), name
            for Q in sylH:
                assert all(H & T == Q for T in sylG if Q <= T), name
            assert any(H & T in sylH for T in sylG), name
        for N in normals:
            sylN = sylow_in(G, N, p)
            Q, image = quotient(G, N)
            sylQ = sylow(Q, p)
            for T in sylG:
                # grp.sylow.sylow-of-normal-subgroup (a)
                assert T & N in sylN, name
                # grp.sylow.sylow-of-quotient (a)
                assert frozenset(image(x) for x in T) in sylQ, name
            # (b) of both: every Sylow subgroup of N and of G/N arises
            assert {T & N for T in sylG} == set(sylN), name
            assert {frozenset(image(x) for x in T) for T in sylG} == set(sylQ), name
            # grp.sylow.frattini-argument, for every Sylow p-subgroup of N
            for R in sylN:
                NR = normaliser(G, R)
                assert product_set(N, NR) == G and product_set(NR, N) == G, name
                assert len(sylN) == len(G) // len(NR), name
                assert len(G) // len(N) == len(NR) // len(N & NR), name
            # divisibility: n_p(N), n_p(G/N) and their product divide n_p(G)
            assert len(sylG) % len(sylN) == 0 and len(sylG) % len(sylQ) == 0, name
            assert len(sylG) % (len(sylN) * len(sylQ)) == 0, name
            # x.grp.sylow.normalisers-and-inheritance.15: N_{G/N}(SN/N) is the image of N_G(S)
            SN = frozenset(image(x) for x in S)
            assert normaliser(Q, SN) == frozenset(image(x) for x in M), name
            assert len(sylQ) == len(G) // len(product_set(N, M)), name
            assert len(sylQ) == len(G) // len(normaliser(G, product_set(S, N))), name
            # grp.sylow.sylow-of-quotient (d)
            assert (S <= N) == (len(SN) == 1) == ((len(G) // len(N)) % p != 0), name
            assert all((T <= N) == (S <= N) for T in sylG), name
            # grp.sylow.normal-sylow-of-normal-subgroup
            if len(sylN) == 1:
                assert is_normal(G, sylN[0]), name
            # x.grp.sylow.normalisers-and-inheritance.18: P Sylow iff both halves are
            for T in subs:
                if len(T) == p_part(len(T), p):
                    both = T & N in sylN and frozenset(image(x) for x in T) in sylQ
                    assert (T in sylG) == both, name
            # x.grp.sylow.normalisers-and-inheritance.16: a normal subgroup containing N_G(S) is G
            if M <= N:
                assert N == G, name
    # grp.sylow.generated-by-sylow: one Sylow subgroup per prime generates G
    primes = prime_divisors(len(G))
    choice = [sylow(G, p)[-1] for p in primes]
    assert closure([x for T in choice for x in gens_of(T)], degree(G)) == G, name
    # grp.sylow.all-sylow-normal: when every Sylow subgroup is normal, the product map is a bijection
    if all(n_p(G, p) == 1 for p in primes):
        prod = {ident(degree(G))}
        for T in choice:
            prod = {mul(a, b) for a in prod for b in T}
        assert prod == set(G), name
        for i, A in enumerate(choice):
            for B in choice[i + 1:]:
                assert all(mul(a, b) == mul(b, a) for a in A for b in B), name
for unit in ["grp.sylow.normaliser-self-normalising", "grp.sylow.self-normalising-sylow",
             "grp.sylow.frattini-argument", "grp.sylow.sylow-of-normal-subgroup",
             "grp.sylow.sylow-of-quotient", "grp.sylow.sylow-of-subgroup",
             "grp.sylow.normal-sylow-of-normal-subgroup", "grp.sylow.generated-by-sylow",
             "grp.sylow.all-sylow-normal"]:
    done(unit + " (instances on the 14 groups of the family only)")

# --- grp.sylow.sylow-of-direct-product (instances) ------------------------------------
for G, H in [(S3, S3), (A4, cyclic(2)), (S3, cyclic(3)), (S3, A4)]:
    GH = direct_product(G, H)
    for p in sorted(set(prime_divisors(len(G))) | set(prime_divisors(len(H)))):
        prods = {frozenset(embed_pair(a, b) for a in A for b in B) for A in sylow(G, p) for B in sylow(H, p)}
        assert set(sylow(GH, p)) == prods
        assert n_p(GH, p) == n_p(G, p) * n_p(H, p)
done("grp.sylow.sylow-of-direct-product (instances only)")

# --- grp.sylow.frattini-argument.proof-transitive-normal-subgroup: the affine example ---
for q in (5, 7):
    Aff = affine(q)
    trans = closure([tuple((x + 1) % q for x in range(q))], q)
    mults = frozenset(tuple((a * x) % q for x in range(q)) for a in range(1, q))
    assert len(Aff) == q * (q - 1) and {g[0] for g in trans} == set(range(q))     # translations transitive
    assert frozenset(g for g in Aff if g[0] == 0) == mults                        # the stabiliser of 0
    assert product_set(trans, mults) == Aff
done("grp.sylow.frattini-argument.proof-transitive-normal-subgroup (the affine example, q = 5, 7)")

# --- grp.sylow.eg-inheritance-in-s4 -----------------------------------------------------
Q4, im4 = quotient(S4, V4)
table = {}
for N, label in [(A4, "A4"), (V4, "V4")]:
    Q, image = quotient(S4, N)
    for p in (2, 3):
        T = sylow(S4, p)[0]
        table[(label, p)] = (len(T & N), len(frozenset(image(x) for x in T)), len(sylow_in(S4, N, p)),
                             len(sylow(Q, p)), n_p(S4, p))
assert table == {("A4", 2): (4, 2, 1, 1, 3), ("A4", 3): (3, 1, 4, 1, 4),
                 ("V4", 2): (4, 2, 1, 3, 3), ("V4", 3): (1, 3, 1, 1, 4)}
assert sylow_in(S4, A4, 2) == [V4]
assert all(T & A4 == V4 for T in sylow(S4, 2))
for T in sylow(S4, 2):                     # each Sylow 2-subgroup is a copy of D_4 containing V_4
    assert len(T) == 8 and V4 <= T and any(mul(a, b) != mul(b, a) for a in T for b in T)
    assert sum(1 for x in T if order(x) == 2) == 5 and sum(1 for x in T if order(x) == 4) == 2
assert set(sylow(S4, 3)) == {closure([g], 4) for g in S4 if order(g) == 3} and n_p(S4, 3) == 4
assert len(Q4) == 6 and all(len(frozenset(im4(x) for x in T)) == 3 and is_normal(Q4, frozenset(im4(x) for x in T))
                            for T in sylow(S4, 3))
assert len({frozenset(im4(x) for x in T) for T in sylow(S4, 2)}) == 3
done("grp.sylow.eg-inheritance-in-s4")

# --- grp.sylow.eg-self-normalising-or-not ------------------------------------------------
data = {}
for name, G in [("S3", S3), ("A4", A4), ("S4", S4), ("A5", A5)]:
    T = sylow(G, 2)[0]
    data[name] = (len(T), len(normaliser(G, T)), n_p(G, 2), len(G) // len(T))
assert data == {"S3": (2, 2, 3, 3), "A4": (4, 12, 1, 3), "S4": (8, 8, 3, 3), "A5": (4, 12, 5, 15)}
VA5 = closure([cyc1([(1, 2), (3, 4)], 5), cyc1([(1, 3), (2, 4)], 5)], 5)
A4in5 = frozenset(g for g in A5 if g[4] == 4)
assert normaliser(A5, VA5) == A4in5 and normaliser(A5, A4in5) == A4in5
assert len({frozenset(conj(g, x) for x in A4in5) for g in A5}) == 5
done("grp.sylow.eg-self-normalising-or-not")

# --- false statements ------------------------------------------------------------------
P12, H13 = closure([cyc1([(1, 2)], 3)], 3), closure([cyc1([(1, 3)], 3)], 3)
assert P12 in sylow(S3, 2) and H13 in sylow(S3, 2) and len(P12 & H13) == 1
assert len(product_set(P12, H13)) == 4 and 6 % 4 != 0
assert any(len(H13 & frozenset(conj(g, x) for x in P12)) == 2 for g in S3)
assert frozenset(conj(cyc1([(2, 3)], 3), x) for x in P12) == H13
done("grp.sylow.false-intersection-with-subgroup-is-sylow")

A4in5_sylow3 = sylow_in(A5, A4in5, 3)
S3in5 = closure([cyc1([(1, 2, 3)], 5), cyc1([(1, 2), (4, 5)], 5)], 5)
assert len(A4in5) == 12 and len(A4in5_sylow3) == 4 and n_p(A5, 3) == 10 and 10 % 4 != 0
assert S3in5 <= A5 and len(S3in5) == 6 and len(sylow_in(A5, S3in5, 2)) == 3 and n_p(A5, 2) == 5 and 5 % 3 != 0
assert not is_normal(A5, A4in5)
for name, G in FAMILY.items():                      # no other group of the family is a witness
    if name != "A5":
        assert len(G) <= 36
        for p in prime_divisors(len(G)):
            assert all(n_p(G, p) % len(sylow_in(G, H, p)) == 0 for H in subgroups(G)), name
done("grp.sylow.false-sylow-count-divides")

Q12 = closure([cyc1([(1, 2), (3, 4)], 4)], 4)
assert Q12 <= V4 and is_normal(A4, V4) and normaliser(A4, Q12) == V4
assert product_set(V4, normaliser(A4, Q12)) == V4 != A4
assert conj(cyc1([(1, 2, 3)], 4), cyc1([(1, 2), (3, 4)], 4)) == cyc1([(2, 3), (1, 4)], 4)
orders2 = [K for K in subgroups(V4) if len(K) == 2]
assert len(orders2) == 3 and Q12 in orders2
assert len({frozenset(conj(g, x) for x in Q12) for g in A4}) == 3          # one class under A_4
assert all({frozenset(conj(g, x) for x in K) for g in V4} == {K} for K in orders2)  # three under V_4
assert all(mul(a, b) == mul(b, a) for a in V4 for b in V4) and len(A4) // len(V4) == 3
done("grp.sylow.false-frattini-for-any-p-subgroup")

assert normaliser(S3, P12) == P12 and product_set(P12, normaliser(S3, P12)) == P12 != S3
assert not is_normal(S3, P12)
assert conj(cyc1([(1, 3)], 3), cyc1([(1, 2)], 3)) == cyc1([(3, 2)], 3)
assert frozenset(conj(cyc1([(1, 3)], 3), x) for x in P12) == closure([cyc1([(2, 3)], 3)], 3)
assert not frozenset(conj(cyc1([(1, 3)], 3), x) for x in P12) <= P12
done("grp.sylow.false-frattini-without-normality")

r4, s4 = cyc1([(1, 2, 3, 4)], 4), cyc1([(2, 4)], 4)
D4 = closure([r4, s4], 4)
N4 = frozenset({ident(4), cyc1([(1, 3), (2, 4)], 4), cyc1([(1, 3)], 4), cyc1([(2, 4)], 4)})
K4 = frozenset({ident(4), s4})
assert len(D4) == 8 and N4 <= D4 and len(D4) // len(N4) == 2 and is_normal(D4, N4)
assert is_normal(N4, K4) and not is_normal(D4, K4) and conj(r4, s4) == cyc1([(1, 3)], 4)
assert sylow_in(D4, N4, 2) == [N4] and K4 not in sylow_in(D4, N4, 2)
assert all(mul(a, b) == mul(b, a) for a in N4 for b in N4)                 # N is abelian
assert frozenset(conj(r4, x) for x in K4) == closure([cyc1([(1, 3)], 4)], 4)
done("grp.sylow.false-normal-in-normal-is-normal")

A3 = alt(3)
QS3, imS3 = quotient(S3, A3)
triv3 = frozenset({ident(3)})
assert sylow_in(S3, A3, 2) == [triv3] and triv3 not in sylow(S3, 2)
assert len(frozenset(imS3(x) for x in triv3)) == 1 and len(sylow(QS3, 2)[0]) == 2
T12 = closure([cyc1([(1, 2)], 4)], 4)
assert frozenset(im4(x) for x in T12) in sylow(Q4, 2) and (T12 & V4) not in sylow_in(S4, V4, 2)
assert T12 not in sylow(S4, 2)
done("grp.sylow.false-one-half-of-inheritance-suffices")

# --- exercises -------------------------------------------------------------------------
# 01: D_6 and its centre
Z6 = frozenset({ident(6), power(r, 3)})
assert is_normal(D6, Z6) and all(mul(g, power(r, 3)) == mul(power(r, 3), g) for g in D6)
Q6, im6 = quotient(D6, Z6)
assert len(Q6) == 6 and any(mul(a, b) != mul(b, a) for a in Q6 for b in Q6)  # non-abelian of order 6
syl2 = sylow(D6, 2)
assert len(syl2) == 3 and all(len(T) == 4 and Z6 <= T for T in syl2)
assert all(all(order(x) <= 2 for x in T) for T in syl2)                       # each is a copy of V_4
assert all(T == frozenset({ident(6), power(r, 3), mul(power(r, i), s), mul(power(r, i + 3), s)})
           for T in syl2 for i in range(6) if mul(power(r, i), s) in T)
assert [len(frozenset(im6(x) for x in T)) for T in syl2] == [2, 2, 2]
assert n_p(Q6, 2) == 3 and n_p(Q6, 3) == 1 and len(sylow_in(D6, Z6, 2)) == 1
assert sylow(D6, 3) == [P2] and len(P2 & Z6) == 1 and len(frozenset(im6(x) for x in P2)) == 3
done("x.grp.sylow.normalisers-and-inheritance.01")

# 02: S_4 / A_4 has order 2; its Sylow 3-subgroup is the trivial subgroup
QA, imA = quotient(S4, A4)
assert len(QA) == 2 and sylow(QA, 3) == [frozenset({ident(2)})]
assert all(frozenset(imA(x) for x in T) == frozenset({ident(2)}) for T in sylow(S4, 3))
done("x.grp.sylow.normalisers-and-inheritance.02")

# 03: the three Sylow 2-subgroups of S_4 meet Sym{1,2,3} in the three subgroups of order 2
S3in4 = frozenset(g for g in S4 if g[3] == 3)
meets = {T & S3in4 for T in sylow(S4, 2)}
assert meets == set(sylow_in(S4, S3in4, 2)) and len(meets) == 3 and all(len(X) == 2 for X in meets)
D4a = closure([cyc1([(1, 2, 3, 4)], 4), cyc1([(1, 3)], 4)], 4)
assert D4a in sylow(S4, 2) and D4a & S3in4 == closure([cyc1([(1, 3)], 4)], 4)
for T in sylow(S4, 2):
    trans = [g for g in T if sum(1 for i in range(4) if g[i] != i) == 2]
    assert len(trans) == 2 and len(T & S3in4) == 2 and (T & S3in4) - {ident(4)} <= set(trans)
assert len(S3in4) == 6 and set(sylow_in(S4, S3in4, 2)) == {closure([cyc1([t], 4)], 4) for t in [(1, 2), (1, 3), (2, 3)]}
for T in sylow(S4, 2):                      # e, two 4-cycles, three double transpositions, two transpositions
    moved = sorted(sum(1 for i in range(4) if g[i] != i) for g in T)
    assert sum(1 for g in T if order(g) == 4) == 2 and sum(1 for g in T if order(g) == 2 and
                                                           sum(1 for i in range(4) if g[i] != i) == 4) == 3
    assert moved.count(2) == 2 and moved.count(0) == 1
for t, u in [((1, 3), (2, 4)), ((1, 4), (2, 3)), ((1, 2), (3, 4))]:   # D_a, D_b, D_c by their transpositions
    T = [X for X in sylow(S4, 2) if cyc1([t], 4) in X][0]
    assert cyc1([u], 4) in T and T & S3in4 == closure([cyc1([t if 4 not in t else u], 4)], 4)
done("x.grp.sylow.normalisers-and-inheritance.03")

# 04: in D_n the Sylow 2-subgroups are self-normalising; the odd ones are normal
for n in range(3, 17):
    Dn = dihedral(n)
    T = sylow(Dn, 2)[0]
    assert normaliser(Dn, T) == T and n_p(Dn, 2) == len(Dn) // len(T)
    for p in prime_divisors(n):
        if p > 2:
            assert n_p(Dn, p) == 1 and normaliser(Dn, sylow(Dn, p)[0]) == Dn
done("x.grp.sylow.normalisers-and-inheritance.04 (n = 3 to 16)")

# 08: S_3 and A_3, p = 2
assert len(A3) == 3 and n_p(S3, 2) == 3 and n_p(QS3, 2) == 1
assert all(frozenset(imS3(x) for x in T) == QS3 for T in sylow(S3, 2)) and len(QS3) == 2
done("x.grp.sylow.normalisers-and-inheritance.08")

# 09: Sym{1,2,3} in S_4 and its subgroup of order 3
assert is_normal(S3in4, P) and not is_normal(S4, S3in4) and not is_normal(S4, P)
assert conj(cyc1([(3, 4)], 4), cyc1([(1, 2, 3)], 4)) == cyc1([(1, 2, 4)], 4)
assert sylow_in(S4, S3in4, 3) == [P]
assert P12 in sylow(P12, 2) and is_normal(P12, P12) and not is_normal(S3, P12)      # first answer
assert conj(cyc1([(1, 3)], 3), cyc1([(1, 2)], 3)) == cyc1([(3, 2)], 3)
assert len(S3in4) == 6 and len(S3in4) // len(P) == 2 and P in sylow(S3in4, 3)       # second answer
assert not is_normal(S3, P12) and not is_normal(S4, S3in4)                         # H not normal in G
done("x.grp.sylow.normalisers-and-inheritance.09")

# 10: a diagonal subgroup of order 2 in S_3 x S_3
S3xS3 = FAMILY["S3xS3"]
t = cyc1([(1, 2)], 3)
diag = frozenset({ident(6), embed_pair(t, t)})
assert diag <= S3xS3
products = {frozenset(embed_pair(a, b) for a in A for b in B) for A in subgroups(S3) for B in subgroups(S3)}
assert diag not in products
box = frozenset(embed_pair(a, b) for a in P12 for b in P12)
assert diag <= box and box in sylow(S3xS3, 2) and n_p(S3xS3, 2) == 9 and n_p(S3xS3, 3) == 1
done("x.grp.sylow.normalisers-and-inheritance.10")

# 17: the Sylow numbers for order 45
assert [d for d in (1, 5) if d % 3 == 1] == [1] and [d for d in (1, 3, 9) if d % 5 == 1] == [1]
done("x.grp.sylow.normalisers-and-inheritance.17 (the arithmetic only)")

# 19: the table, as triples (n_p(N), n_p(G/N), n_p(G)); the divisibility on the family is asserted above
def triple(G, N, p):
    return (len(sylow_in(G, N, p)), n_p(quotient(G, N)[0], p), n_p(G, p))


assert [triple(S4, A4, 2), triple(S4, A4, 3), triple(S4, V4, 2), triple(S4, V4, 3)] == \
    [(1, 1, 3), (4, 1, 4), (1, 3, 3), (1, 1, 4)]
assert [triple(D6, Z6, 2), triple(D6, Z6, 3), triple(S3, A3, 2), triple(S3, A3, 3)] == \
    [(1, 3, 3), (1, 1, 1), (1, 1, 3), (1, 1, 1)]
assert normaliser(S4, P) & V4 == frozenset({ident(4)})
assert len(sylow_in(S4, V4, 3)) * len(sylow(Q4, 3)) == 1 and n_p(S4, 3) == 4
done("x.grp.sylow.normalisers-and-inheritance.19 (instances on the family, and S_4 with V_4, p = 3)")

# 20: the subgroup generated by all Sylow p-subgroups
def generated_by_sylows(G, p):
    return closure([x for T in sylow(G, p) for x in T], degree(G))


D5 = FAMILY["D5"]
C5 = closure([rot(5)], 5)
table20 = {
    ("S3", 2): generated_by_sylows(S3, 2) == S3, ("S3", 3): generated_by_sylows(S3, 3) == A3,
    ("A4", 2): generated_by_sylows(A4, 2) == V4, ("A4", 3): generated_by_sylows(A4, 3) == A4,
    ("S4", 2): generated_by_sylows(S4, 2) == S4, ("S4", 3): generated_by_sylows(S4, 3) == A4,
    ("D5", 2): generated_by_sylows(D5, 2) == D5, ("D5", 5): generated_by_sylows(D5, 5) == C5,
    ("A5", 2): generated_by_sylows(A5, 2) == A5, ("A5", 3): generated_by_sylows(A5, 3) == A5,
    ("A5", 5): generated_by_sylows(A5, 5) == A5,
}
assert all(table20.values())
normal_S4 = sorted((len(K) for K in subgroups(S4) if is_normal(S4, K)))
assert normal_S4 == [1, 4, 12, 24] and {K for K in subgroups(S4) if is_normal(S4, K) and len(K) == 4} == {V4}
assert [k for k in normal_S4 if (24 // k) % 2 == 1] == [24] and [k for k in normal_S4 if (24 // k) % 3] == [12, 24]
refl5 = [g for g in D5 if order(g) == 2]
assert len(refl5) == 5 and all(closure([a, b], 5) == D5 for a in refl5 for b in refl5 if a != b)
assert all(len(T) == 3 for G in (A4, S4, A5) for T in sylow(G, 3))
for name, G in FAMILY.items():
    for p in prime_divisors(len(G)):
        K0 = generated_by_sylows(G, p)
        assert is_normal(G, K0) and (len(G) // len(K0)) % p != 0, name
        smallest = [K for K in subgroups(G) if is_normal(G, K) and (len(G) // len(K)) % p != 0]
        assert all(K0 <= K for K in smallest), name
assert is_normal(A5, generated_by_sylows(A5, 2)) and len(generated_by_sylows(A5, 2)) > 1
done("x.grp.sylow.normalisers-and-inheritance.20")
