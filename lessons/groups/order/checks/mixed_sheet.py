"""Checks of the concrete claims in 13-mixed-sheet.md.

Run from the cluster directory: python3 checks/mixed_sheet.py
Plain Python; no third-party packages. Finite groups are built as permutation groups
on 0, 1, ..., n-1: a permutation is a tuple p with p[i] the image of i, and products
are taken right to left, as in the lesson: (a b)(i) = a(b(i)). Points are numbered
from 0 here and from 1 in the lesson. Q_8 is turned into a permutation group by its
action on itself by left multiplication. Statements about infinite groups are not
checked here; where a finite stand-in is checked, the comment says so.
"""
from itertools import combinations, product
from math import factorial, gcd


def done(unit):
    print("ok", unit)


# --- permutation groups ----------------------------------------------------------------

def mul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def identity(n):
    return tuple(range(n))


def inv(g):
    out = [0] * len(g)
    for i, x in enumerate(g):
        out[x] = i
    return tuple(out)


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def pw(g, k):
    out = identity(len(g))
    for _ in range(k):
        out = mul(g, out)
    return out


def closure(gens, n):
    group = {identity(n)}
    frontier = [identity(n)]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = mul(h, g)
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
    return frozenset(group)


def degree(G):
    return len(next(iter(G)))


def subgroups(G):
    """Every subgroup of the finite group G: close the cyclic subgroups under joins.

    Every subgroup of a finite group is the join of the cyclic subgroups it contains,
    so joining one cyclic subgroup at a time reaches all of them.
    """
    n = degree(G)
    cyclic = {closure([g], n) for g in G}
    subs = set(cyclic)
    frontier = list(subs)
    while frontier:
        new = []
        for H in frontier:
            for C in cyclic:
                if not C <= H:
                    J = closure(list(H | C), n)
                    if J not in subs:
                        subs.add(J)
                        new.append(J)
        frontier = new
    return sorted(subs, key=lambda H: (len(H), sorted(H)))


def join(H, K):
    return closure(list(H | K), degree(H))


def conj(g, H):
    return frozenset(mul(mul(g, h), inv(g)) for h in H)


def is_normal(H, G):
    return all(conj(g, H) == H for g in G)


def is_cyclic(H):
    return any(closure([g], degree(H)) == H for g in H)


def order(g):
    k, x = 1, g
    while x != identity(len(g)):
        x = mul(g, x)
        k += 1
    return k


def maximal_subgroups(subs, G):
    proper = [H for H in subs if H != G]
    return [H for H in proper if not any(H < K for K in proper)]


def is_chain(subs):
    return all(H <= K or K <= H for H, K in combinations(subs, 2))


def normal_closure(H, G):
    return closure([mul(mul(g, h), inv(g)) for g in G for h in H], degree(G))


def core(H, G):
    out = H
    for g in G:
        out = out & conj(g, H)
    return frozenset(out)


def normaliser(H, G):
    return frozenset(g for g in G if conj(g, H) == H)


def centraliser(H, G):
    return frozenset(g for g in G if all(mul(g, h) == mul(h, g) for h in H))


def left_cosets(H, G):
    return {frozenset(mul(g, h) for h in H) for g in G}


def right_cosets(H, G):
    return {frozenset(mul(h, g) for h in H) for g in G}


def complements(x, subs, bottom, top):
    return [y for y in subs if x & y == bottom and join(x, y) == top]


def is_boolean(subs, bottom, top):
    """Is the finite lattice Sub(G) isomorphic to the lattice of all subsets of a set?

    It is iff S -> join of S, from the subsets of the set of atoms, is an order isomorphism:
    an isomorphism with P(X) sends the singletons to the atoms and every set to the join
    of its singletons, and conversely such a map is an isomorphism with P(atoms).
    """
    atoms = [H for H in subs if H != bottom and not any(bottom < K < H for K in subs)]
    image = {}
    for k in range(len(atoms) + 1):
        for S in combinations(range(len(atoms)), k):
            J = bottom
            for i in S:
                J = join(J, atoms[i])
            image[frozenset(S)] = J
    if len(set(image.values())) != len(subs) or len(image) != len(subs):
        return False
    return all((S <= T) == (image[S] <= image[T]) for S in image for T in image)


def is_distributive(subs):
    for x, y, z in product(subs, repeat=3):
        if x & join(y, z) != join(x & y, x & z):
            return False
    return True


def cyclic_group(n):
    if n == 1:
        return frozenset([(0,)])
    return closure([cyc(n, tuple(range(n)))], n)


def dihedral(n):
    """D_n, of order 2n, on the vertices 0, ..., n-1 of a regular n-gon (n >= 3)."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return closure([r, s], n), r, s


def direct(G, H):
    """G x H acting on the disjoint union of their point sets."""
    m = degree(G)
    return frozenset(tuple(list(g) + [m + x for x in h]) for g in G for h in H)


def cayley(elts, op):
    idx = {x: i for i, x in enumerate(elts)}
    return frozenset(tuple(idx[op(g, x)] for x in elts) for g in elts), idx


def sign(p):
    sgn, seen = 1, set()
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            sgn *= (-1) ** (length - 1)
    return sgn


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def primes_of(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]


def squarefree(n):
    return all(n % (p * p) for p in primes_of(n))


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


# --- the groups ----------------------------------------------------------------------------

C = {n: cyclic_group(n) for n in range(1, 41)}
for n in (60,):
    C[n] = cyclic_group(n)
S3 = closure([cyc(3, (0, 1)), cyc(3, (0, 1, 2))], 3)
E3 = frozenset([identity(3)])
T12 = closure([cyc(3, (0, 1))], 3)
T13 = closure([cyc(3, (0, 2))], 3)
T23 = closure([cyc(3, (1, 2))], 3)
A3 = closure([cyc(3, (0, 1, 2))], 3)

va, vb = cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3))
V4 = closure([va, vb], 4)
E4 = frozenset([identity(4)])

r, s = cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))       # r = (1 2 3 4), s = (2 4)
D4 = closure([r, s], 4)
r2 = pw(r, 2)
Z_D4 = closure([r2], 4)
R4 = closure([r], 4)
K1 = closure([s, r2], 4)
K2 = closure([mul(r, s), r2], 4)
D4named = {"1": E4, "Z": Z_D4, "<s>": closure([s], 4), "<r2s>": closure([mul(r2, s)], 4),
           "<rs>": closure([mul(r, s)], 4), "<r3s>": closure([mul(pw(r, 3), s)], 4),
           "<r>": R4, "K1": K1, "K2": K2, "D4": D4}
D4name = {H: x for x, H in D4named.items()}

S4 = closure([cyc(4, (0, 1)), cyc(4, (0, 1, 2, 3))], 4)
A4 = frozenset(g for g in S4 if sign(g) == 1)

QUNITS = "1ijk"
QTAB = {("1", x): (1, x) for x in QUNITS}
QTAB.update({(x, "1"): (1, x) for x in QUNITS})
QTAB.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
             ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
             ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})


def qmul(a, b):
    sg, u = QTAB[(a[1], b[1])]
    return (a[0] * b[0] * sg, u)


Q8, _ = cayley([(e, u) for e in (1, -1) for u in QUNITS], qmul)

C2 = C[2]
GROUPS = {
    "C1": C[1], "C2": C[2], "C3": C[3], "C4": C[4], "V4": V4, "C5": C[5], "C6": C[6], "S3": S3,
    "C7": C[7], "C8": C[8], "C4xC2": direct(C[4], C2), "C2^3": direct(direct(C2, C2), C2),
    "D4": D4, "Q8": Q8, "C9": C[9], "C3xC3": direct(C[3], C[3]), "D5": dihedral(5)[0],
    "C12": C[12], "A4": A4, "D6": dihedral(6)[0], "C3xV4": direct(C[3], V4),
    "C2xC8": direct(C2, C[8]), "C4xC4": direct(C[4], C[4]), "D8": dihedral(8)[0], "S4": S4,
}
SUB = {name: subgroups(G) for name, G in GROUPS.items()}
TRIV = {name: frozenset([identity(degree(G))]) for name, G in GROUPS.items()}


def sub_of(G):
    for name, H in GROUPS.items():
        if H == G:
            return SUB[name]
    return subgroups(G)


# --- grp.order.pair-c8-and-c30 -------------------------------------------------------------------
S8, S30 = sub_of(C[8]), subgroups(C[30])
assert len(S8) == 4 and is_chain(S8) and len(maximal_subgroups(S8, C[8])) == 1
assert len(S30) == 8 and not is_chain(S30)
assert sorted(len(M) for M in maximal_subgroups(S30, C[30])) == [6, 10, 15]
assert is_boolean(S30, frozenset([identity(30)]), C[30])
# H -> the set of primes dividing |H| is an order isomorphism onto the subsets of {2, 3, 5}
lab = {H: frozenset(primes_of(len(H))) for H in S30}
assert len(set(lab.values())) == 8
assert all((H <= K) == (lab[H] <= lab[K]) for H in S30 for K in S30)
done("grp.order.pair-c8-and-c30")


# --- grp.order.one-maximal-subgroup: the three conditions agree on every group of the list -----
def prime_power(n):
    return n > 1 and len(primes_of(n)) == 1


tested = 0
for name, G in list(GROUPS.items()) + [("C%d" % n, C[n]) for n in range(2, 41)]:
    if len(G) == 1:
        continue
    subs = sub_of(G)
    one_max = len(maximal_subgroups(subs, G)) == 1
    chain = is_chain(subs)
    cpk = is_cyclic(G) and prime_power(len(G))
    assert one_max == chain == cpk, name
    if one_max:
        (M,) = maximal_subgroups(subs, G)
        assert len(G) // len(M) == primes_of(len(G))[0]
        assert all(H <= M for H in subs if H != G)
    tested += 1
# in C_n the maximal subgroups are those of index p, one for each prime p dividing n
for n in range(2, 41):
    ms = maximal_subgroups(sub_of(C[n]), C[n])
    assert sorted(n // len(M) for M in ms) == primes_of(n)
done("grp.order.one-maximal-subgroup (%d groups)" % tested)


# --- grp.order.boolean-subgroup-lattice ---------------------------------------------------------
for n in list(range(1, 41)) + [60]:
    subs = sub_of(C[n])
    assert is_boolean(subs, frozenset([identity(degree(C[n]))]), C[n]) == squarefree(n), n
for name, G in GROUPS.items():
    if not is_cyclic(G):
        assert not is_boolean(SUB[name], TRIV[name], G), name
# Proof B: two distinct atoms of a Boolean lattice span a subgroup with exactly four subgroups,
# here cyclic of order pq; in C_30 every pair of atoms commutes and has distinct prime orders.
atoms30 = [H for H in S30 if len(H) in (2, 3, 5)]
for A, B in combinations(atoms30, 2):
    L = join(A, B)
    assert len([H for H in S30 if H <= L]) == 4 and len(L) == len(A) * len(B)
# Proof B uses that a group with exactly four subgroups and two subgroups of prime order is C_pq:
# C_{p^3} has one subgroup of prime order
for n in (8, 27):
    assert len([H for H in sub_of(C[n]) if len(H) in primes_of(n)]) == 1
done("grp.order.boolean-subgroup-lattice (C_n, n <= 40 and n = 60, and the non-cyclic groups of the list)")


# --- grp.order.finite-index-sublattice: instances in finite groups -----------------------------
for name in ("S3", "D4", "A4", "S4", "Q8", "D6", "C12"):
    G, subs = GROUPS[name], SUB[name]
    for H in subs:
        n = len(G) // len(H)
        K = core(H, G)
        # the core is the kernel of the action on the left cosets of H
        cos = list(left_cosets(H, G))
        kernel = frozenset(g for g in G if all(frozenset(mul(g, x) for x in X) == X for X in cos))
        assert kernel == K and K <= H and is_normal(K, G)
        idx = len(G) // len(K)
        assert idx % n == 0 and factorial(n) % idx == 0
        # H has at most n conjugates, as many as the index of its normaliser
        conjs = {conj(g, H) for g in G}
        assert len(conjs) == len(G) // len(normaliser(H, G)) <= n
        # the subgroups above H, and the intersections, have the indices stated
        for L in subs:
            if H <= L:
                assert n % (len(G) // len(L)) == 0
            assert len(G) // len(H & L) <= n * (len(G) // len(L))
done("grp.order.finite-index-sublattice (S3, D4, A4, S4, Q8, D6, C12)")


# --- grp.order.false-normal-subgroup-of-same-index ----------------------------------------------
assert core(T12, S3) == E3 and len(S3) // len(T12) == 3
assert [N for N in subgroups(S3) if is_normal(N, S3) and N <= T12] == [E3]
done("grp.order.false-normal-subgroup-of-same-index")


# --- grp.order.false-complemented-means-squarefree-cyclic -----------------------------------------
def complemented(subs, bottom, top):
    return all(complements(x, subs, bottom, top) for x in subs)


assert complemented(SUB["V4"], E4, V4) and not is_cyclic(V4)
for name in ("C1", "C2", "C3"):
    assert is_cyclic(GROUPS[name]) and squarefree(len(GROUPS[name]))
assert not complemented(SUB["C4"], TRIV["C4"], GROUPS["C4"])
assert complemented(SUB["S3"], E3, S3)
for H in SUB["V4"]:
    if len(H) == 2:
        assert sorted(len(K) for K in complements(H, SUB["V4"], E4, V4)) == [2, 2]
done("grp.order.false-complemented-means-squarefree-cyclic")


# --- grp.order.eg-c8-c12-c30 ----------------------------------------------------------------------
S12 = sub_of(C[12])
assert sorted(len(M) for M in maximal_subgroups(S12, C[12])) == [4, 6]
assert not is_chain(S12) and not is_boolean(S12, TRIV["C12"], C[12])
compl12 = {len(H): sorted(len(K) for K in complements(H, S12, TRIV["C12"], C[12])) for H in S12}
assert compl12 == {1: [12], 2: [], 3: [4], 4: [3], 6: [], 12: [1]}
done("grp.order.eg-c8-c12-c30")


# --- grp.order.eg-cores-by-conjugates-and-cosets ----------------------------------------------------
conjs = {conj(g, T12) for g in S3}
assert conjs == {T12, T13, T23}
H = D4named["<s>"]
assert {D4name[conj(g, H)] for g in D4} == {"<s>", "<r2s>"}
assert core(H, D4) == E4 and len(D4) // len(H) == 4
assert core(Z_D4, D4) == Z_D4
assert len(normaliser(H, D4)) == 4 and normaliser(H, D4) == K1
done("grp.order.eg-cores-by-conjugates-and-cosets")


# --- Exercises 1 to 4: the relation A below-some B on subsets of a poset -------------------------
def dom(A, B, le):
    return all(any(le(a, b) for b in B) for a in A)


usual = lambda a, b: a <= b
assert dom({1, 5, 9}, {2, 11}, usual)
assert [(a, min(b for b in (2, 11) if a <= b)) for a in (1, 5, 9)] == [(1, 2), (5, 11), (9, 11)]
assert not dom({2, 11}, {1, 5, 9}, usual)
assert not dom({1, 5, 12}, {2, 11}, usual)
incl = lambda H, K: H <= K
order2 = [T12, T13, T23]
assert not dom(order2, [A3], incl) and not dom([A3], order2, incl)
assert dom(order2, [S3], incl) and dom(order2 + [A3, E3], [S3], incl)
done("x.grp.order.mixed-sheet.01")

assert dom({1, 2}, {2}, usual) and dom({2}, {1, 2}, usual)
# in the divisors of 12 under divisibility, A ~ B forces A and B to meet the maximal element 12 alike
P12 = divisors(12)
dv = lambda a, b: b % a == 0
subsets12 = [set(S) for k in range(len(P12) + 1) for S in combinations(P12, k)]
for A in subsets12:
    for B in subsets12:
        if dom(A, B, dv) and dom(B, A, dv):
            assert (12 in A) == (12 in B)
            assert {x for x in P12 if any(dv(x, a) for a in A)} == {x for x in P12 if any(dv(x, b) for b in B)}
# the relation is reflexive and transitive on these 64 subsets, and not antisymmetric
for A in subsets12:
    assert dom(A, A, dv)
assert any(dom(A, B, dv) and dom(B, A, dv) and A != B for A in subsets12 for B in subsets12)
done("x.grp.order.mixed-sheet.02")

# no single b in B lies above all of A, although A is dominated by B
assert dom({2, 3}, {2, 3}, dv) and not any(dv(2, b) and dv(3, b) for b in (2, 3))
assert dom([T12, T13], [T12, T13], incl) and not any(T12 <= K and T13 <= K for K in [T12, T13])
# B with a greatest element always gives a single b; in a chain every finite non-empty B has one
for A in subsets12:
    for B in subsets12:
        if dom(A, B, dv) and any(all(dv(x, g) for x in B) for g in B):
            assert any(all(dv(a, b) for a in A) for b in B)
# in a lattice, lcm(B) lies above A but need not lie in B
assert 6 not in {2, 3}
# B finite and P a chain: fails only at B empty (A = B = empty, A below B, no b at all) ...
assert dom(set(), set(), usual) and not any(True for b in set())
# ... and holds for every non-empty B in a finite chain (here 0 < 1 < ... < 5)
chain6 = list(range(6))
subsets6 = [set(S) for k in range(7) for S in combinations(chain6, k)]
for A in subsets6:
    for B in subsets6:
        if B and dom(A, B, usual):
            assert any(all(usual(a, b) for a in A) for b in B)
# B finite and non-empty in a lattice is not enough: the witness {2, 3} in (N, |) above
assert dom({2, 3}, {2, 3}, dv) and not any(all(dv(a, b) for a in (2, 3)) for b in (2, 3))
done("x.grp.order.mixed-sheet.03")


def maximal_in(A, le):
    return {a for a in A if not any(le(a, x) and x != a for x in A)}


for A in subsets12:
    for B in subsets12:
        equiv = dom(A, B, dv) and dom(B, A, dv)
        assert equiv == (maximal_in(A, dv) == maximal_in(B, dv))
# in a finite group: the proper subgroups and the maximal subgroups dominate each other;
# the 2-subgroups and the Sylow 2-subgroups of S_4 dominate each other
for name in ("S3", "D4", "A4", "S4"):
    G, subs = GROUPS[name], SUB[name]
    proper = [H for H in subs if H != G]
    mx = maximal_subgroups(subs, G)
    assert dom(proper, mx, incl) and dom(mx, proper, incl)
subsS4 = SUB["S4"]
two = [H for H in subsS4 if len(H) in (1, 2, 4, 8)]
syl2 = [H for H in subsS4 if len(H) == 8]
assert len(syl2) == 3 and dom(two, syl2, incl) and dom(syl2, two, incl)
assert maximal_in(two, incl) == set(syl2)
done("x.grp.order.mixed-sheet.04")


# --- Exercise 5: rules on residues, cosets and classes ----------------------------------------------
def rule_on_classes(classes, f):
    """Return None if the rule is not constant on some class, else the map class -> value."""
    out = {}
    for X in classes:
        vals = {f(x) for x in X}
        if len(vals) != 1:
            return None
        out[X] = vals.pop()
    return out


def residues(n):
    return [frozenset(x for x in range(0, 120) if x % n == k) for k in range(n)]


m_a = rule_on_classes(residues(12), lambda x: x % 4)
assert m_a is not None and len(set(m_a.values())) == 4
m_b = rule_on_classes(residues(4), lambda x: x % 12)
assert m_b is None
m_c = rule_on_classes(residues(4), lambda x: (3 * x) % 12)
assert m_c is not None and len(set(m_c.values())) == 4
assert all((m_c[residues(4)[x]] + m_c[residues(4)[y]]) % 12 == m_c[residues(4)[(x + y) % 4]]
           for x in range(4) for y in range(4))
m_d = rule_on_classes(list(left_cosets(A3, S3)), sign)
assert m_d is not None and set(m_d.values()) == {1, -1}
m_e = rule_on_classes(list(left_cosets(T12, S3)), lambda g: frozenset(conj(x, frozenset([g])) for x in S3))
assert m_e is None
classesS4 = {frozenset(mul(mul(x, g), inv(x)) for x in S4) for g in S4}
m_f = rule_on_classes(list(classesS4), order)
assert m_f is not None and len(classesS4) == 5 and sorted(m_f.values()) == [1, 2, 2, 3, 4]
m_g = rule_on_classes(list(left_cosets(T12, S3)), lambda g: frozenset(mul(h, inv(g)) for h in T12))
assert m_g is not None and len(set(m_g.values())) == 3 and set(m_g.values()) == right_cosets(T12, S3)
done("x.grp.order.mixed-sheet.05")


# --- Exercise 6: short statements -----------------------------------------------------------------------
# (b) M maximal, N normal not inside M: MN = G (instances in the list)
for name in ("S3", "D4", "A4", "S4", "Q8", "D6", "C3xV4"):
    G, subs = GROUPS[name], SUB[name]
    for M in maximal_subgroups(subs, G):
        for N in subs:
            if is_normal(N, G) and not N <= M:
                assert frozenset(mul(m, x) for m in M for x in N) == G
# (c) an order-preserving bijection from Sub(C_6) onto the chain Sub(C_8) exists
S6 = sub_of(C[6])
f = {H: K for H, K in zip(sorted(S6, key=len), sorted(S8, key=len))}
assert all(f[H] <= f[K] for H in S6 for K in S6 if H <= K) and len(set(f.values())) == 4
assert not is_chain(S6) and is_chain(S8)
# (d) in A_4 the maximal subgroups V and <(1 2 3)> meet in 1, which is not maximal in V
VA = closure([va, vb], 4)
T = closure([cyc(4, (0, 1, 2))], 4)
assert {VA, T} <= set(maximal_subgroups(SUB["A4"], A4))
assert VA & T == E4 and E4 not in maximal_subgroups(subgroups(VA), VA)
# (e) [K : H cap K] <= [G : H] for every pair in the list
for name in ("S3", "D4", "A4", "S4"):
    G, subs = GROUPS[name], SUB[name]
    for H in subs:
        for K in subs:
            assert len(K) // len(H & K) <= len(G) // len(H)
# (g) D_4: every maximal subgroup is normal and <s> is not
assert all(is_normal(M, D4) for M in maximal_subgroups(SUB["D4"], D4)) and not is_normal(D4named["<s>"], D4)
done("x.grp.order.mixed-sheet.06")


# --- Exercise 7: lattices that are, or are not, subgroup lattices -----------------------------------
for n in (8, 27):
    assert len(sub_of(C[n])) == 4 and is_chain(sub_of(C[n]))
for n in (6, 10, 15, 21, 35):
    subs = sub_of(C[n])
    assert len(subs) == 4 and is_boolean(subs, frozenset([identity(n)]), C[n])
assert is_boolean(S30, frozenset([identity(30)]), C[30])
# the groups with exactly five subgroups, C_{p^4} and V_4, give a chain and the diamond
S16 = subgroups(cyclic_group(16))
assert len(S16) == 5 and is_chain(S16)
assert len(SUB["V4"]) == 5 and not is_chain(SUB["V4"])
assert len([H for H in SUB["V4"] if len(H) == 2]) == 3
done("x.grp.order.mixed-sheet.07")


# --- Exercise 8: congruences, transversals, maximal chains --------------------------------------------
def congruences(G):
    els = sorted(G)
    count = 0
    for part in set_partitions(els):
        cls = {}
        for i, block in enumerate(part):
            for x in block:
                cls[x] = i
        if all(cls[mul(z, x)] == cls[mul(z, y)] and cls[mul(x, z)] == cls[mul(y, z)]
               for block in part for x in block for y in block for z in els):
            count += 1
    return count


for name, expected in (("S3", 3), ("D4", 6), ("Q8", 6), ("C6", 4)):
    assert congruences(GROUPS[name]) == expected == len([N for N in SUB[name] if is_normal(N, GROUPS[name])]), name
assert len([N for N in SUB["C12"] if is_normal(N, GROUPS["C12"])]) == 6
cos = [sorted(X) for X in left_cosets(T12, S3)]
trans = [frozenset(t) for t in product(*cos)]
assert len(trans) == 8
rc = right_cosets(T12, S3)
both = [t for t in trans if all(len(t & X) == 1 for X in rc)]
assert len(both) == 4


def maximal_chains(subs, bottom, top):
    up = {H: [K for K in subs if H < K and not any(H < L < K for L in subs)] for H in subs}

    def count(H):
        return 1 if H == top else sum(count(K) for K in up[H])
    return count(bottom)


assert maximal_chains(SUB["D4"], E4, D4) == 7
assert maximal_chains(SUB["Q8"], TRIV["Q8"], Q8) == 3
assert maximal_chains(SUB["S3"], E3, S3) == 4
assert maximal_chains(SUB["C12"], TRIV["C12"], C[12]) == 3
done("x.grp.order.mixed-sheet.08")


# --- Exercise 9: covering by proper subgroups ----------------------------------------------------------
def has_v4_quotient(G, subs):
    for N in subs:
        if is_normal(N, G) and len(G) == 4 * len(N) and all(mul(g, g) in N for g in G):
            return True
    return False


def covered_by_three(G, subs):
    mx = maximal_subgroups(subs, G)
    return any(A | B | Cc == G for A, B, Cc in combinations(mx, 3)) or \
        any(A | B == G for A, B in combinations(mx, 2)) or any(A == G for A in mx)


for name, G in GROUPS.items():
    subs = SUB[name]
    proper_union = frozenset().union(*[H for H in subs if H != G]) if len(G) > 1 else frozenset()
    assert (proper_union == G) == (not is_cyclic(G)), name
    assert not any(A | B == G for A, B in combinations([H for H in subs if H != G], 2)), name
    assert covered_by_three(G, subs) == has_v4_quotient(G, subs), name
assert [n for n in GROUPS if covered_by_three(GROUPS[n], SUB[n])] == \
    ["V4", "C4xC2", "C2^3", "D4", "Q8", "D6", "C3xV4", "C2xC8", "C4xC4", "D8"]
done("x.grp.order.mixed-sheet.09")


# --- Exercises 10 and 11: two and three maximal subgroups ------------------------------------------------
three = []
for name, G in list(GROUPS.items()) + [("C%d" % n, C[n]) for n in range(2, 41)]:
    subs = sub_of(G)
    k = len(maximal_subgroups(subs, G))
    if k == 2:
        assert is_cyclic(G) and len(primes_of(len(G))) == 2, name
    if k == 3 and not is_cyclic(G):
        three.append(name)
        assert len(primes_of(len(G))) == 1 and len(G) % 2 == 0
        Phi = frozenset.intersection(*maximal_subgroups(subs, G))
        assert len(G) == 4 * len(Phi) and is_normal(Phi, G)
assert sorted(set(three)) == sorted(["V4", "C4xC2", "D4", "Q8", "C2xC8", "C4xC4", "D8"])
assert len(maximal_subgroups(SUB["C3xV4"], GROUPS["C3xV4"])) == 4
assert len(maximal_subgroups(SUB["C2^3"], GROUPS["C2^3"])) == 7
assert len(maximal_subgroups(SUB["S3"], S3)) == 4
assert len(maximal_subgroups(SUB["A4"], A4)) == 5
done("x.grp.order.mixed-sheet.10")
done("x.grp.order.mixed-sheet.11")


# --- Exercise 12: closures and interiors in D_4 -------------------------------------------------------
table12 = {  # H: (normal closure, core, normaliser, double centraliser)
    "1": ("1", "1", "D4", "Z"), "Z": ("Z", "Z", "D4", "Z"),
    "<s>": ("K1", "1", "K1", "K1"), "<r2s>": ("K1", "1", "K1", "K1"),
    "<rs>": ("K2", "1", "K2", "K2"), "<r3s>": ("K2", "1", "K2", "K2"),
    "<r>": ("<r>", "<r>", "D4", "<r>"), "K1": ("K1", "K1", "D4", "K1"),
    "K2": ("K2", "K2", "D4", "K2"), "D4": ("D4", "D4", "D4", "D4"),
}
maps = {
    "ncl": lambda H: normal_closure(H, D4), "core": lambda H: core(H, D4),
    "nzr": lambda H: normaliser(H, D4), "cc": lambda H: centraliser(centraliser(H, D4), D4),
}
for x, H in D4named.items():
    got = tuple(D4name[maps[m](H)] for m in ("ncl", "core", "nzr", "cc"))
    assert got == table12[x], (x, got)
SD4 = SUB["D4"]


def monotone(f):
    return all(f(H) <= f(K) for H in SD4 for K in SD4 if H <= K)


def closure_op(f):
    return monotone(f) and all(H <= f(H) and f(f(H)) == f(H) for H in SD4)


def interior_op(f):
    return monotone(f) and all(f(H) <= H and f(f(H)) == f(H) for H in SD4)


assert closure_op(maps["ncl"]) and closure_op(maps["cc"]) and interior_op(maps["core"])
assert not monotone(maps["nzr"]) and all(H <= maps["nzr"](H) for H in SD4)
assert maps["nzr"](maps["nzr"](D4named["<s>"])) == D4 != K1
done("x.grp.order.mixed-sheet.12")


# --- Exercise 16: the shapes of Sub(C_n) --------------------------------------------------------------
rows = {8: (4, 1, True, False, 2), 12: (6, 2, False, False, 4), 30: (8, 3, False, True, 8),
        36: (9, 2, False, False, 4), 60: (12, 3, False, False, 8)}
for n, (ns, nm, ch, bo, nc) in rows.items():
    G = C[n] if n in C else cyclic_group(n)
    subs = sub_of(G)
    bottom = frozenset([identity(n)])
    comp = [H for H in subs if complements(H, subs, bottom, G)]
    assert (len(subs), len(maximal_subgroups(subs, G)), is_chain(subs), is_boolean(subs, bottom, G),
            len(comp)) == (ns, nm, ch, bo, nc), n
    assert sorted(len(H) for H in comp) == sorted(d for d in divisors(n) if gcd(d, n // d) == 1)
    assert all(len(complements(H, subs, bottom, G)) == 1 for H in comp)
    assert nc == 2 ** len(primes_of(n))
done("x.grp.order.mixed-sheet.16")


# --- Exercise 17: more subgroups than elements --------------------------------------------------------
counts = {name: (len(SUB[name]), len(GROUPS[name])) for name in
          ("C1", "C2", "C3", "C4", "V4", "C5", "C6", "S3", "C7", "C8", "C4xC2", "C2^3", "D4", "Q8")}
assert counts == {"C1": (1, 1), "C2": (2, 2), "C3": (2, 3), "C4": (3, 4), "V4": (5, 4), "C5": (2, 5),
                  "C6": (4, 6), "S3": (6, 6), "C7": (2, 7), "C8": (4, 8), "C4xC2": (8, 8),
                  "C2^3": (16, 8), "D4": (10, 8), "Q8": (6, 8)}
more = sorted(n for n, (a, b) in counts.items() if a > b)
assert more == ["C2^3", "D4", "V4"]


def gauss(n, k, q=2):
    num, den = 1, 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def elem_ab(n):
    G = C2
    for _ in range(n - 1):
        G = direct(G, C2)
    return G


for n in range(1, 5):
    assert len(subgroups(elem_ab(n))) == sum(gauss(n, k) for k in range(n + 1))
assert [sum(gauss(n, k) for k in range(n + 1)) for n in range(1, 7)] == [2, 5, 16, 67, 374, 2825]
for n in range(2, 7):
    assert sum(gauss(n, k) for k in range(n + 1)) > 2 ** n


def sigma(n):
    return sum(divisors(n))


for n in range(3, 13):
    assert len(subgroups(dihedral(n)[0])) == len(divisors(n)) + sigma(n), n
# D_1 = C_2 and D_2 = V_4 also have d(n) + sigma(n) subgroups
assert len(subgroups(C2)) == 2 == len(divisors(1)) + sigma(1) and len(C2) == 2 * 1
assert len(SUB["V4"]) == 5 == len(divisors(2)) + sigma(2)
over = [n for n in range(1, 61) if len(divisors(n)) + sigma(n) > 2 * n]
equal = [n for n in range(1, 61) if len(divisors(n)) + sigma(n) == 2 * n]
assert equal == [1, 3, 14, 52] and over[:12] == [2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 28, 30]
assert all(n % 2 == 0 for n in over)
odd_over = [n for n in range(3, 1001, 2) if len(divisors(n)) + sigma(n) > 2 * n]
assert odd_over == [315, 945] and (len(divisors(315)), sigma(315)) == (12, 624)
for k in range(1, 12):
    n = 2 ** k
    assert len(divisors(n)) + sigma(n) == 2 * n + k
for p in (3, 5, 7, 11, 13):
    assert len(divisors(2 * p)) + sigma(2 * p) == 3 * p + 7
done("x.grp.order.mixed-sheet.17")


# --- Exercise 18: the count behind the bound on the index of an intersection ---------------------------
assert len(S3) // len(T12 & T13) == 6 <= 3 * 3
VA_, T_ = VA, T
assert len(A4) // len(VA_ & T_) == 12 == 3 * 4
done("x.grp.order.mixed-sheet.18")


# --- Exercise 19: cores in S_4 and A_4 ------------------------------------------------------------------
H1 = closure([cyc(4, (0, 1))], 4)
H2 = closure([cyc(4, (0, 1, 2, 3))], 4)
H3 = closure([cyc(4, (0, 1, 2, 3)), cyc(4, (0, 2))], 4)
H4 = frozenset(g for g in S4 if g[3] == 3)
H5 = A4
expect = [(H1, 12, E4), (H2, 6, E4), (H3, 3, V4), (H4, 4, E4), (H5, 2, A4)]
for H, n, K in expect:
    assert len(S4) // len(H) == n and core(H, S4) == K
    assert (len(S4) // len(K)) % n == 0 and factorial(n) % (len(S4) // len(K)) == 0
assert len({conj(g, H2) for g in S4}) == 3 and len({conj(g, H3) for g in S4}) == 3
assert len({conj(g, H4) for g in S4}) == 4
T3 = closure([cyc(4, (0, 1, 2))], 4)
assert len(A4) // len(T3) == 4 and core(T3, A4) == E4 and len({conj(g, T3) for g in A4}) == 4
# the bound n! is attained exactly for the Sylow 2-subgroup, the point stabiliser and A_4
attained = [i for i, (H, n, K) in enumerate(expect) if len(S4) // len(K) == factorial(n)]
assert attained == [2, 3, 4] and len(A4) // len(core(T3, A4)) != factorial(4)
done("x.grp.order.mixed-sheet.19")


# --- Exercise 20: shapes of subgroup lattices ------------------------------------------------------------
sqf3 = [n for n in range(1, 200) if squarefree(n) and len(primes_of(n)) == 3]
assert sqf3[0] == 30
assert complemented(SUB["V4"], E4, V4) and not is_distributive(SUB["V4"])
for name in ("C1", "C2", "C3", "C4"):
    assert is_distributive(SUB[name])
assert is_distributive(SUB["C4"]) and not complemented(SUB["C4"], TRIV["C4"], GROUPS["C4"])
assert not is_distributive(SUB["S3"]) and complemented(SUB["S3"], E3, S3)
done("x.grp.order.mixed-sheet.20")


# --- Exercise 21: a finite stand-in for the direct sum of C_p over a set of primes ------------------------
# C_2 x C_3 x C_5 x C_7 is cyclic of order 210; its subgroups are the products of factors.
G210 = direct(direct(direct(C[2], C[3]), C[5]), C[7])
assert is_cyclic(G210) and len(G210) == 210
assert is_boolean(subgroups(G210), frozenset([identity(17)]), G210)
done("x.grp.order.mixed-sheet.21")
