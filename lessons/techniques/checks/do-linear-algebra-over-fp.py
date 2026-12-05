"""Checks of the concrete claims in lessons/techniques/do-linear-algebra-over-fp.md.

Run from the repository root or from lessons/techniques:
    python3 lessons/techniques/checks/do-linear-algebra-over-fp.py
Needs sympy (pip install sympy), used for coset enumeration and a Smith normal form.

Conventions. A finite group is a triple (elements, mul, identity) with elements a list of
hashable objects. Subgroups are frozensets. Subgroups, normality, automorphisms and
homomorphisms are found by brute force (closing up joins of cyclic subgroups, trying
permutations, following the Cayley graph), never by the vector-space description that the
lesson is about, so that the script checks the move instead of repeating it.
"""
from itertools import combinations, permutations, product

from sympy import Matrix
from sympy.combinatorics.coset_table import coset_enumeration_r
from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group
from sympy.matrices.normalforms import smith_normal_form


def done(unit):
    print("ok", unit)


# --- generic finite groups --------------------------------------------------------------
def closure(gens, mul, e):
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return frozenset(seen)


def power(g, k, mul, e):
    out = e
    for _ in range(k):
        out = mul(out, g)
    return out


def order(g, mul, e):
    k, x = 1, g
    while x != e:
        x = mul(x, g)
        k += 1
    return k


def inverse(g, mul, e):
    return power(g, order(g, mul, e) - 1, mul, e)


def subgroups(G):
    els, mul, e = G
    cyc = {closure([g], mul, e) for g in els}
    subs = set(cyc)
    frontier = set(cyc)
    while frontier:
        new = set()
        for H in frontier:
            for C in cyc:
                if not C <= H:
                    J = closure(list(H | C), mul, e)
                    if J not in subs:
                        new.add(J)
        subs |= new
        frontier = new
    return subs


def is_normal(H, G):
    els, mul, e = G
    return all(mul(mul(g, h), inverse(g, mul, e)) in H for g in els for h in H)


def maximal_subgroups(G, subs=None):
    full = frozenset(G[0])
    subs = subs if subs is not None else subgroups(G)
    proper = [H for H in subs if H != full]
    return [H for H in proper if not any(H < K for K in proper)]


def frattini(G):
    out = frozenset(G[0])
    for M in maximal_subgroups(G):
        out &= M
    return out


def derived_times_powers(G, p):
    els, mul, e = G
    gens = [mul(mul(x, y), mul(inverse(x, mul, e), inverse(y, mul, e))) for x in els for y in els]
    gens += [power(x, p, mul, e) for x in els]
    return closure(gens, mul, e)


def is_abelian(G):
    els, mul, e = G
    return all(mul(x, y) == mul(y, x) for x in els for y in els)


def least_generators(G):
    els, mul, e = G
    n = len(els)
    for k in range(0, 6):
        for S in combinations(els, k):
            if len(closure(list(S), mul, e)) == n:
                return k
    raise AssertionError("more than 5 generators")


def irredundant_generating_sets(G, maxsize=5):
    els, mul, e = G
    n = len(els)
    out = []
    for k in range(0, maxsize + 1):
        for S in combinations(els, k):
            if len(closure(list(S), mul, e)) != n:
                continue
            if all(len(closure([x for x in S if x != s], mul, e)) != n for s in S):
                out.append(S)
    return out


def count_homs(G, gens, H, onto=False):
    """Homomorphisms G -> H, found by trying every list of images of gens and building
    the map along the Cayley graph; a list works when no edge gives two values."""
    els, mul, e = G
    hels, hmul, he = H
    total = 0
    for imgs in product(hels, repeat=len(gens)):
        phi = {e: he}
        frontier = [e]
        ok = True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, t in zip(gens, imgs):
                    y, v = mul(x, g), hmul(phi[x], t)
                    if y in phi:
                        if phi[y] != v:
                            ok = False
                            break
                    else:
                        phi[y] = v
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok and len(phi) == len(els):
            if not onto or set(phi.values()) == set(hels):
                total += 1
    return total


# --- particular groups -------------------------------------------------------------------
def abelian(*ns):
    els = list(product(*[range(n) for n in ns]))
    return (els, lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns)), tuple(0 for _ in ns))


def direct(G, H):
    els = [(g, h) for g in G[0] for h in H[0]]
    return (els, lambda x, y: (G[1](x[0], y[0]), H[1](x[1], y[1])), (G[2], H[2]))


def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):  # p after q
    return tuple(p[i] for i in q)


def perm_group(gens):
    n = len(gens[0])
    e = tuple(range(n))
    return (list(closure(gens, pmul, e)), pmul, e)


def sign(p):
    seen, cycles = set(), 0
    for i in range(len(p)):
        if i not in seen:
            cycles += 1
            j = i
            while j not in seen:
                seen.add(j)
                j = p[j]
    return (-1) ** (len(p) - cycles)


S4 = perm_group([perm(4, (1, 2, 3, 4)), perm(4, (1, 2))])
A4 = ([g for g in S4[0] if sign(g) == 1], pmul, S4[2])
S3 = perm_group([perm(3, (1, 2, 3)), perm(3, (1, 2))])
D4 = perm_group([perm(4, (1, 2, 3, 4)), perm(4, (1, 3))])


def fp_group(names, relators_fn):
    """A finite group given by a presentation, as the permutations of the cosets of the
    trivial subgroup (its regular representation), found by coset enumeration."""
    F = free_group(names)
    gens = F[1:]
    G = FpGroup(F[0], relators_fn(*gens))
    C = coset_enumeration_r(G, [])
    C.compress()
    C.standardize()
    cols = [C.A.index(g) for g in gens]
    perms = [tuple(row[c] for row in C.table) for c in cols]
    return perm_group(perms)


def heisenberg(p):
    els = list(product(range(p), repeat=3))
    mul = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)
    return (els, mul, (0, 0, 0))


def mat_mul(A, B, p):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))


def mat_det2(A, p):
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p


def gl2(p):
    out = []
    for a, b, c, d in product(range(p), repeat=4):
        A = ((a, b), (c, d))
        if mat_det2(A, p):
            out.append(A)
    return out


def count_aut(G):
    """Automorphisms of a small group: permutations of the non-identity elements that
    preserve the product."""
    els, mul, e = G
    rest = [x for x in els if x != e]
    total = 0
    for img in permutations(rest):
        f = dict(zip(rest, img))
        f[e] = e
        if all(f[mul(x, y)] == mul(f[x], f[y]) for x in els for y in els):
            total += 1
    return total


def gaussian(n, k, p):
    num = den = 1
    for i in range(k):
        num *= p ** (n - i) - 1
        den *= p ** (k - i) - 1
    return num // den


def count_by_order(subs):
    out = {}
    for H in subs:
        out[len(H)] = out.get(len(H), 0) + 1
    return out


# =========================================================================================
# Three problems first (not units)
# Problem 1: subsets of {1,2,3,4} under symmetric difference; subgroups of order 4.
subsets = [frozenset(s) for k in range(5) for s in combinations(range(1, 5), k)]
P1 = (subsets, lambda x, y: x ^ y, frozenset())
assert len(subsets) == 16
assert count_by_order(subgroups(P1))[4] == 35
assert (15 * 14) // (3 * 2) == 35
print("ok problem 1")

# Problem 2: a finite 2-group with exactly 7 subgroups of index 2 needs 3 generators.
two_groups = {
    "C2^3": abelian(2, 2, 2),
    "D4 x C2": direct(D4, abelian(2)),
    "C4 x C2 x C2": abelian(4, 2, 2),
    "Q8 x C2": direct(fp_group("a b", lambda a, b: [a**4, a**2 * b**-2, b * a * b**-1 * a]), abelian(2)),
    "D4": D4,
    "C8": abelian(8),
    "C4 x C4": abelian(4, 4),
}
for name, G in two_groups.items():
    subs = subgroups(G)
    idx2 = sum(1 for H in subs if 2 * len(H) == len(G[0]))
    d = least_generators(G)
    assert idx2 == 2 ** d - 1, name
    if idx2 == 7:
        assert d == 3, name
print("ok problem 2 (instances: index-2 count is 2^d - 1 in seven 2-groups)")

# Problem 3: Z^n / 2Z^n has 2^n elements; checked through the Smith normal form of 2I.
for n in (2, 3):
    snf = smith_normal_form(Matrix.eye(n) * 2)
    assert [snf[i, i] for i in range(n)] == [2] * n
print("ok problem 3 (Z^n / 2Z^n for n = 2, 3)")

# =========================================================================================
# eg-subgroups-of-elementary-abelian
for p, n in [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2), (7, 2)]:
    E = abelian(*([p] * n))
    counts = count_by_order(subgroups(E))
    for k in range(n + 1):
        assert counts.get(p ** k, 0) == gaussian(n, k, p), (p, n, k)
    assert sum(counts.values()) == sum(gaussian(n, k, p) for k in range(n + 1))
assert gaussian(2, 1, 2) == 3 and gaussian(3, 1, 2) == 7 and gaussian(3, 2, 2) == 7
assert gaussian(4, 2, 2) == 35 and gaussian(2, 1, 5) == 6
assert (8 - 1) * (8 - 2) * (8 - 4) == 168 and (4 - 1) * (4 - 2) == 6
done("tech.do-linear-algebra-over-fp.eg-subgroups-of-elementary-abelian")

# eg-automorphisms-are-matrices
assert count_aut(abelian(2, 2)) == 6 == (4 - 1) * (4 - 2)
assert count_aut(abelian(2, 2, 2)) == 168 == (8 - 1) * (8 - 2) * (8 - 4)
assert (9 - 1) * (9 - 3) == 48
# Aut(C_3^2) by images of the two standard generators (every pair is tested as a map).
E = abelian(3, 3)
auts = 0
for u, v in product(E[0], repeat=2):
    f = {(a, b): ((a * u[0] + b * v[0]) % 3, (a * u[1] + b * v[1]) % 3) for a, b in E[0]}
    if len(set(f.values())) == 9 and all(f[E[1](x, y)] == E[1](f[x], f[y]) for x in E[0] for y in E[0]):
        auts += 1
assert auts == 48
assert count_aut(abelian(4, 2)) == 8
assert count_aut(abelian(8)) == 4
done("tech.do-linear-algebra-over-fp.eg-automorphisms-are-matrices")

# eg-rank-of-a-free-group (instances): F_n / F_n' F_n^p has order p^n.
def fp_order(names, rels_fn):
    return len(fp_group(names, rels_fn)[0])


assert fp_order("x y", lambda x, y: [x**2, y**2, x * y * x**-1 * y**-1]) == 4
assert fp_order("x y z", lambda x, y, z: [x**2, y**2, z**2, x*y*x**-1*y**-1, x*z*x**-1*z**-1, y*z*y**-1*z**-1]) == 8
assert fp_order("x y", lambda x, y: [x**3, y**3, x * y * x**-1 * y**-1]) == 9
assert fp_order("x y z", lambda x, y, z: [x**3, y**3, z**3, x*y*x**-1*y**-1, x*z*x**-1*z**-1, y*z*y**-1*z**-1]) == 27
print("ok tech.do-linear-algebra-over-fp.eg-rank-of-a-free-group (instances only)")

# eg-burnside-basis
Q8 = fp_group("a b", lambda a, b: [a**4, a**2 * b**-2, b * a * b**-1 * a])
H27 = heisenberg(3)
U4 = None  # built below for exercise 15
for name, G, p, d, phi in [("D4", D4, 2, 2, 2), ("Q8", Q8, 2, 2, 2), ("H27", H27, 3, 2, 3),
                            ("D4 x C2", direct(D4, abelian(2)), 2, 3, 2)]:
    Phi = frattini(G)
    assert Phi == derived_times_powers(G, p), name
    assert len(Phi) == phi, name
    assert least_generators(G) == d, name
    assert len(maximal_subgroups(G)) == (p ** d - 1) // (p - 1), name
    assert all(p * len(M) == len(G[0]) and is_normal(M, G) for M in maximal_subgroups(G)), name
# D4: Phi = <r^2>, the three maximal subgroups.
r, s = perm(4, (1, 2, 3, 4)), perm(4, (1, 3))
r2 = pmul(r, r)
assert frattini(D4) == frozenset({D4[2], r2})
assert set(maximal_subgroups(D4)) == {closure([r], pmul, D4[2]), closure([r2, s], pmul, D4[2]),
                                      closure([r2, pmul(r, s)], pmul, D4[2])}
# H27: Phi is the centre, there are 4 maximal subgroups.
Z27 = frozenset(x for x in H27[0] if all(H27[1](x, y) == H27[1](y, x) for y in H27[0]))
assert frattini(H27) == Z27 and len(Z27) == 3
done("tech.do-linear-algebra-over-fp.eg-burnside-basis")

# eg-minimal-normal-irreducible
# A_4 and V_4.
V4 = frozenset(g for g in A4[0] if order(g, pmul, A4[2]) <= 2)
assert len(V4) == 4 and is_normal(V4, A4)
assert not any(is_normal(H, A4) for H in subgroups(A4) if len(H) == 2)
t = perm(4, (1, 2, 3))
assert all(pmul(pmul(t, v), inverse(t, pmul, A4[2])) != v for v in V4 if v != A4[2])
# The group of order 56: affine maps x -> A^k x + v of F_2^3, A the companion matrix of x^3 + x + 1.
def mat3(rows):
    return tuple(tuple(r) for r in rows)


A = mat3([[0, 0, 1], [1, 0, 1], [0, 1, 0]])
I3 = mat3([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
assert mat_mul(A, A, 2) != I3 and power(A, 7, lambda X, Y: mat_mul(X, Y, 2), I3) == I3
# char poly of A is x^3 + x + 1: A^3 + A + I = 0
A2 = mat_mul(A, A, 2)
A3 = mat_mul(A2, A, 2)
assert all((A3[i][j] + A[i][j] + I3[i][j]) % 2 == 0 for i in range(3) for j in range(3))


def apply(M, v, p):
    return tuple(sum(M[i][k] * v[k] for k in range(len(v))) % p for i in range(len(v)))


def aff_mul(p):
    def mul(f, g):  # f after g; an affine map is (M, w): x -> Mx + w
        M, w = f
        N, u = g
        return (mat_mul(M, N, p), tuple((a + b) % p for a, b in zip(apply(M, u, p), w)))
    return mul


m2 = aff_mul(2)
zero3 = (0, 0, 0)
e56 = (I3, zero3)
G56 = (list(closure([(A, zero3), (I3, (1, 0, 0)), (I3, (0, 1, 0)), (I3, (0, 0, 1))], m2, e56)), m2, e56)
assert len(G56[0]) == 56
N8 = frozenset((I3, v) for v in product(range(2), repeat=3))
assert is_normal(N8, G56)
subN = subgroups((list(N8), m2, e56))
assert [len(H) for H in subN if is_normal(H, G56)] and sorted(len(H) for H in subN if is_normal(H, G56)) == [1, 8]
assert all(apply(A, v, 2) != v for v in product(range(2), repeat=3) if v != zero3)
assert len(subN) == 16  # so 14 proper non-trivial subgroups of N
AI = tuple(tuple((A[i][j] + I3[i][j]) % 2 for j in range(3)) for i in range(3))
A2A = tuple(tuple((A2[i][j] + A[i][j]) % 2 for j in range(3)) for i in range(3))
assert mat_mul(AI, A2A, 2) == I3
# Contrast: the cyclic permutation matrix B leaves <(1,1,1)> and the sum-zero plane invariant.
B = mat3([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
G24 = (list(closure([(B, zero3), (I3, (1, 0, 0)), (I3, (0, 1, 0)), (I3, (0, 0, 1))], m2, e56)), m2, e56)
assert len(G24[0]) == 24
assert sorted(len(H) for H in subN if is_normal(H, G24)) == [1, 2, 4, 8]
done("tech.do-linear-algebra-over-fp.eg-minimal-normal-irreducible")

# =========================================================================================
# false-abelian-p-group-is-a-vector-space
def order_p_subgroups(G, p):
    return sum(1 for H in subgroups(G) if len(H) == p)


assert order_p_subgroups(abelian(4), 2) == 1 and (4 - 1) // (2 - 1) == 3
assert order_p_subgroups(abelian(4, 2), 2) == 3 and (8 - 1) // (2 - 1) == 7
assert order_p_subgroups(abelian(9), 3) == 1
# smaller abelian p-groups satisfy the formula: C_2, C_3, V_4
assert order_p_subgroups(abelian(2), 2) == 1 and order_p_subgroups(abelian(3), 3) == 1
assert order_p_subgroups(abelian(2, 2), 2) == 3
# Omega_1 of C_4 x C_2 has order 4.
assert sum(1 for x in abelian(4, 2)[0] if all((2 * a) % n == 0 for a, n in zip(x, (4, 2)))) == 4
# in Z/4, the "scalar" 3 = 1 mod 2 acts differently from 1
assert (3 * 1) % 4 != (1 * 1) % 4
done("tech.do-linear-algebra-over-fp.false-abelian-p-group-is-a-vector-space")

# false-irredundant-sets-have-one-size
C6 = abelian(6)
sizes6 = {len(S) for S in irredundant_generating_sets(C6)}
assert sizes6 == {1, 2}
irr6 = irredundant_generating_sets(C6)
assert ((1,),) in irr6 and ((2,), (3,)) in irr6
for G in [abelian(1), abelian(2), abelian(3), abelian(4), abelian(2, 2), abelian(5)]:
    assert len({len(S) for S in irredundant_generating_sets(G)}) == 1
assert irredundant_generating_sets(abelian(1)) == [()]  # C_1: only the empty set
S4gens2 = (perm(4, (1, 2, 3, 4)), perm(4, (1, 2)))
S4gens3 = (perm(4, (1, 2)), perm(4, (2, 3)), perm(4, (3, 4)))
for S in (S4gens2, S4gens3):
    assert len(closure(list(S), pmul, S4[2])) == 24
    assert all(len(closure([x for x in S if x != y], pmul, S4[2])) < 24 for y in S)
assert len(frattini(C6)) == 1 and len(frattini(S4)) == 1
# C_6 -> C_2 x C_3, x -> (x mod 2, x mod 3): 3 -> (1, 0), 2 -> (0, 2), 1 -> (1, 1); an isomorphism.
crt = {x: (x % 2, x % 3) for x in range(6)}
assert len(set(crt.values())) == 6 and all(crt[(x + y) % 6] == ((x + y) % 2, (x + y) % 3) for x in range(6) for y in range(6))
assert crt[3] == (1, 0) and crt[2] == (0, 2) and crt[1] == (1, 1)
done("tech.do-linear-algebra-over-fp.false-irredundant-sets-have-one-size")

# The cue (not a unit): normal subgroups of index p are the preimages of the hyperplanes of
# G / G'G^p, so there are (p^d - 1)/(p - 1) of them with p^d = |G / G'G^p|; checked in S_3, S_4,
# A_4 and D_4 for p = 2, 3. S_3 has three subgroups of index 3, none normal, and S_3 / S_3'S_3^3
# is trivial.
for G in (S3, S4, A4, D4):
    subsG = subgroups(G)
    for p in (2, 3):
        q = len(G[0]) // len(derived_times_powers(G, p))
        d = 0
        while p ** d < q:
            d += 1
        assert p ** d == q
        normal_idx = [H for H in subsG if p * len(H) == len(G[0]) and is_normal(H, G)]
        assert len(normal_idx) == (p ** d - 1) // (p - 1)
        assert all(derived_times_powers(G, p) <= H for H in normal_idx)
idx3 = [H for H in subgroups(S3) if 3 * len(H) == 6]
assert len(idx3) == 3 and not any(is_normal(H, S3) for H in idx3)
assert len(derived_times_powers(S3, 3)) == 6
print("ok the cue (normal subgroups of index p; S_3)")

# false-exponent-p-is-enough
e27 = H27[2]
assert all(power(x, 3, H27[1], e27) == e27 for x in H27[0]) and not is_abelian(H27)
subs27 = count_by_order(subgroups(H27))
subsC3 = count_by_order(subgroups(abelian(3, 3, 3)))
assert subs27[3] == 13 and subsC3[3] == 13
assert subs27[9] == 4 and subsC3[9] == 13
# Aut(H27): generating pairs that extend to homomorphisms from the standard generators.
a27, b27 = (1, 0, 0), (0, 1, 0)
assert len(closure([a27, b27], H27[1], e27)) == 27
auts27 = 0
for x, y in product(H27[0], repeat=2):
    if len(closure([x, y], H27[1], e27)) != 27:
        continue
    phi = {e27: e27}
    frontier, ok = [e27], True
    while frontier and ok:
        new = []
        for g in frontier:
            for gen, img in ((a27, x), (b27, y)):
                k, v = H27[1](g, gen), H27[1](phi[g], img)
                if k in phi:
                    ok = ok and phi[k] == v
                else:
                    phi[k] = v
                    new.append(k)
        frontier = new
    if ok:
        auts27 += 1
assert auts27 == 432 == (27 - 3) * (27 - 9)
assert (27 - 1) * (27 - 3) * (27 - 9) == 11232
# the non-abelian groups of order 8 have exponent 4: so no non-abelian group of exponent 2 or
# order below 27 with exponent 3; groups of order 3 and 9 are abelian (cited).
assert max(order(g, pmul, D4[2]) for g in D4[0]) == 4
done("tech.do-linear-algebra-over-fp.false-exponent-p-is-enough")

# =========================================================================================
# Near techniques (not units)
# work in a quotient: subgroups of order p^2 containing N, for D4 with N = <r^2> and H27 with N = Z.
assert sum(1 for H in subgroups(D4) if len(H) == 4 and r2 in H) == 3
assert sum(1 for H in subgroups(H27) if len(H) == 9 and Z27 <= H) == 4
Q8x = Q8
ZQ8 = frozenset(x for x in Q8x[0] if all(pmul(x, y) == pmul(y, x) for y in Q8x[0]))
ZD4 = frozenset(x for x in D4[0] if all(pmul(x, y) == pmul(y, x) for y in D4[0]))
assert len(ZQ8) == 2 and len(ZD4) == 2
# abelianise: Q8 x C4.
Q8C4 = direct(Q8, abelian(4))
subsQ8C4 = subgroups(Q8C4)
assert sum(1 for H in subsQ8C4 if 2 * len(H) == 32) == 7
qa = [g for g in Q8[0] if order(g, pmul, Q8[2]) == 4]
gensQ = None
for x, y in combinations(qa, 2):
    if len(closure([x, y], pmul, Q8[2])) == 8:
        gensQ = (x, y)
        break
gens = [(gensQ[0], (0,)), (gensQ[1], (0,)), (Q8[2], (1,))]
assert len(closure(gens, Q8C4[1], Q8C4[2])) == 32
assert count_homs(Q8C4, gens, abelian(4)) == 16
assert count_homs(Q8C4, gens, abelian(2)) == 8
# work in a quotient: elements of odd order lie in every subgroup of index 2 (S_4, D_6).
D6 = perm_group([perm(6, (1, 2, 3, 4, 5, 6)), perm(6, (2, 6), (3, 5))])
assert len(D6[0]) == 12
for G in (S4, D6):
    idx2 = [H for H in subgroups(G) if 2 * len(H) == len(G[0])]
    odd = [g for g in G[0] if order(g, pmul, G[2]) % 2 == 1]
    assert idx2 and all(g in H for H in idx2 for g in odd)
assert all(g in frozenset(A4[0]) for g in S4[0] if order(g, pmul, S4[2]) == 3)  # 3-cycles lie in A_4
# discard non-generators: SL_2(F_3).
SL23 = [M for M in gl2(3) if mat_det2(M, 3) == 1]
m3 = lambda X, Y: mat_mul(X, Y, 3)
I2 = ((1, 0), (0, 1))
SL = (SL23, m3, I2)
assert len(SL23) == 24
PhiSL = frattini(SL)
assert PhiSL == frozenset({I2, ((2, 0), (0, 2))})
maxSL = maximal_subgroups(SL)
assert sorted(len(M) for M in maxSL) == [6, 6, 6, 6, 8]
assert least_generators(SL) == 2
assert all(any(closure([g], m3, I2) == M for g in M) for M in maxSL if len(M) == 6)
SLder = closure([m3(m3(x, y), m3(inverse(x, m3, I2), inverse(y, m3, I2))) for x in SL23 for y in SL23], m3, I2)
assert len(SLder) == 8
assert not SLder <= PhiSL  # so SL / {+-I} is not abelian
assert not is_abelian(SL)
# count by successive choices: generating pairs of S_3.
assert sum(1 for x in S3[0] for y in S3[0] if len(closure([x, y], pmul, S3[2])) == 6) == 18
print("ok near techniques")

# =========================================================================================
# Exercises
# 01: subgroups of C_5 x C_5.
subs55 = subgroups(abelian(5, 5))
assert len(subs55) == 8 and count_by_order(subs55) == {1: 1, 5: 6, 25: 1}
assert sum(1 for H in subs55 if any(closure([g], *abelian(5, 5)[1:]) == H for g in H)) == 7
done("x.tech.do-linear-algebra-over-fp.01")

# 02 (instance only): exponent 2 forces commutativity in C2^3; D4 has exponent 4.
assert all(order(g, *abelian(2, 2, 2)[1:]) <= 2 for g in abelian(2, 2, 2)[0]) and is_abelian(abelian(2, 2, 2))
assert not is_abelian(D4) and max(order(g, pmul, D4[2]) for g in D4[0]) == 4
print("ok x.tech.do-linear-algebra-over-fp.02 (instances only)")

# 03: homomorphisms A4 -> C4 and S4 -> C4; the contrast with the target C2 x C2.
gensA4 = [perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4))]
assert len(closure(gensA4, pmul, A4[2])) == 12
assert count_homs(A4, gensA4, abelian(4)) == 1
assert count_homs(S4, list(S4gens2), abelian(4)) == 2
assert len(derived_times_powers(A4, 2)) == 12  # A_4 / A_4' A_4^2 is trivial
assert 24 // len(derived_times_powers(S4, 2)) == 2  # S_4 / S_4' S_4^2 has order 2
assert count_homs(S4, list(S4gens2), abelian(2, 2)) == 4
assert 4 // len(derived_times_powers(abelian(4), 2)) == 2 and count_homs(abelian(4), [(1,)], abelian(4)) == 4
# Route B: S_4 is generated by its 6 transpositions, A_4 by its 8 three-cycles; S_4^2 = A_4;
# the elements of C_4 of order dividing 2 are {0, 2}; there are 2 homomorphisms S_4 -> C_2.
transp = [g for g in S4[0] if sum(1 for i in range(4) if g[i] != i) == 2]
assert len(transp) == 6 and len(closure(transp, pmul, S4[2])) == 24
three_cycles = [g for g in A4[0] if order(g, pmul, A4[2]) == 3]
assert len(three_cycles) == 8 and len(closure(three_cycles, pmul, A4[2])) == 12
assert closure([power(g, 2, pmul, S4[2]) for g in S4[0]], pmul, S4[2]) == frozenset(A4[0])
assert [x for x in abelian(4)[0] if (2 * x[0]) % 4 == 0] == [(0,), (2,)]
assert count_homs(S4, list(S4gens2), abelian(2)) == 2
done("x.tech.do-linear-algebra-over-fp.03")

# 04: the Heisenberg group has order 27, exponent 3 and is not abelian (the closing remark).
assert len(H27[0]) == 27 and not is_abelian(H27)
assert all(order(g, H27[1], H27[2]) == 3 for g in H27[0] if g != H27[2])
done("x.tech.do-linear-algebra-over-fp.04")

# 05: least number of generators of C2 x C6 x C10 x C15.
ns = (2, 6, 10, 15)
G05 = abelian(*ns)
assert len(G05[0]) == 1800
twoG = {tuple((2 * a) % n for a, n in zip(x, ns)) for x in G05[0]}
assert len(G05[0]) // len(twoG) == 8
snf = smith_normal_form(Matrix.diag(*ns))
assert sorted(abs(snf[i, i]) for i in range(4)) == [1, 2, 30, 30]
# three explicit generators (the lesson argues through C_30 x C_30 x C_2 instead)
assert len(closure([(1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 1)], *G05[1:])) == 1800
done("x.tech.do-linear-algebra-over-fp.05")

# 06: subgroups of S4 isomorphic to V4.
subsS4 = subgroups(S4)
four = [H for H in subsS4 if len(H) == 4]
klein = [H for H in four if all(order(g, pmul, S4[2]) <= 2 for g in H)]
assert len(four) == 7 and len(klein) == 4
assert sum(1 for H in klein if any(sign(g) == -1 for g in H)) == 3
done("x.tech.do-linear-algebra-over-fp.06")

# 07: ab, bc, ca in F(a,b,c): exponent sums mod 2 are dependent, mod 3 independent.
vecs = [(1, 1, 0), (0, 1, 1), (1, 0, 1)]
assert tuple(sum(v[i] for v in vecs) % 2 for i in range(3)) == (0, 0, 0)
assert Matrix(vecs).det() == 2
assert Matrix(vecs).det() % 3 != 0
C222 = abelian(2, 2, 2)
assert len(closure(vecs, *C222[1:])) == 4
done("x.tech.do-linear-algebra-over-fp.07")

# 08 (index only): <b, a^2, a b a^-1> has index 2 in F(a, b); Schreier's count 2(2-1)+1 = 3.
Ffree, fa, fb = free_group("a b")
assert FpGroup(Ffree, []).index([fb, fa**2, fa * fb * fa**-1]) == 2
assert 2 * (2 - 1) + 1 == 3
print("ok x.tech.do-linear-algebra-over-fp.08 (index and count only)")

# 09: the additive group of F_4. Elements a + b w with w^2 = w + 1, stored as (a, b).
F4 = list(product(range(2), repeat=2))
add4 = lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)


def mul4(x, y):
    a, b = x
    c, d = y
    # (a + b w)(c + d w) = ac + (ad + bc) w + bd w^2, and w^2 = w + 1
    return ((a * c + b * d) % 2, (a * d + b * c + b * d) % 2)


assert count_aut((F4, add4, (0, 0))) == 6
frob = {x: mul4(x, x) for x in F4}
assert len(set(frob.values())) == 4
assert all(frob[add4(x, y)] == add4(frob[x], frob[y]) for x in F4 for y in F4)
assert not any(all(frob[x] == mul4(c, x) for x in F4) for c in F4)
linear4 = [c for c in F4 if c != (0, 0)]
assert len(linear4) == 3 and all(len({mul4(c, x) for x in F4}) == 4 for c in linear4)
done("x.tech.do-linear-algebra-over-fp.09")


# 11: surjective homomorphisms C_3^3 -> C_3^2, and their kernels.
E3, E2 = abelian(3, 3, 3), abelian(3, 3)
basis3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
assert count_homs(E3, basis3, E2) == 9 ** 3
surj, kernels = 0, set()
for imgs in product(E2[0], repeat=3):
    f = {x: tuple(sum(x[i] * imgs[i][j] for i in range(3)) % 3 for j in range(2)) for x in E3[0]}
    assert all(f[E3[1](x, y)] == E2[1](f[x], f[y]) for x in E3[0] for y in E3[0])
    if len(set(f.values())) == 9:
        surj += 1
        kernels.add(frozenset(x for x in E3[0] if f[x] == (0, 0)))
assert surj == 624 == (27 - 1) * (27 - 3)
assert len(kernels) == 13 and all(len(K) == 3 for K in kernels)
assert 624 // 48 == 13
done("x.tech.do-linear-algebra-over-fp.11")

# 12: the remark on S_3.
subsS3 = subgroups(S3)
assert sorted(len(M) for M in maximal_subgroups(S3, subsS3)) == [2, 2, 2, 3]
assert len(frattini(S3)) == 1 and not is_abelian(S3)
assert 6 // len(derived_times_powers(S3, 2)) == 2 and len(derived_times_powers(S3, 3)) == 6
assert least_generators(S3) == 2
done("x.tech.do-linear-algebra-over-fp.12")

# 13 (instances): F_2 / squares has order 4 and F_3 / squares order 8 (presentations above).
assert fp_order("x y", lambda x, y: [x**2, y**2, (x * y)**2]) == 4
assert fp_order("x y z", lambda x, y, z: [x**2, y**2, z**2, (x*y)**2, (x*z)**2, (y*z)**2]) == 8
print("ok x.tech.do-linear-algebra-over-fp.13 (instances only)")

# 14: no group of order 16 has irredundant generating sets of two sizes.
order16 = {
    "C16": abelian(16),
    "C8 x C2": abelian(8, 2),
    "C4 x C4": abelian(4, 4),
    "C4 x C2 x C2": abelian(4, 2, 2),
    "C2^4": abelian(2, 2, 2, 2),
    "D8": fp_group("r s", lambda r, s: [r**8, s**2, (s * r)**2]),
    "Q16": fp_group("a b", lambda a, b: [a**8, b**2 * a**-4, b * a * b**-1 * a]),
    "SD16": fp_group("a b", lambda a, b: [a**8, b**2, b * a * b**-1 * a**-3]),
    "M16": fp_group("a b", lambda a, b: [a**8, b**2, b * a * b**-1 * a**-5]),
    "D4 x C2": direct(D4, abelian(2)),
    "Q8 x C2": direct(Q8, abelian(2)),
    "C4 : C4": fp_group("a b", lambda a, b: [a**4, b**4, b * a * b**-1 * a]),
    "C4 o D4": fp_group("x y z", lambda x, y, z: [x**2, y**2, z**4, x*z*x**-1*z**-1, y*z*y**-1*z**-1, (x*y)**2 * z**-2]),
    "C2^2 : C4": fp_group("a b c", lambda a, b, c: [a**2, b**2, c**4, a*b*a**-1*b**-1, c*a*c**-1*(a*b)**-1, c*b*c**-1*b**-1]),
}


def invariant(G):
    els, mul, e = G
    orders = tuple(sorted(order(g, mul, e) for g in els))
    Z = [x for x in els if all(mul(x, y) == mul(y, x) for y in els)]
    zorders = tuple(sorted(order(z, mul, e) for z in Z))
    squares = len({mul(x, x) for x in els})
    return (is_abelian(G), orders, zorders, squares, len(subgroups(G)))


invs = {}
for name, G in order16.items():
    assert len(G[0]) == 16, name
    invs[name] = invariant(G)
    d = least_generators(G)
    # an irredundant generating set of k elements gives a strictly increasing chain of k + 1
    # subgroups, so in a group of order 16 it has at most 4 elements: the search is complete
    sizes = {len(S) for S in irredundant_generating_sets(G, maxsize=4)}
    assert sizes == {d}, (name, sizes)
    assert len(G[0]) // len(frattini(G)) == 2 ** d, name
assert len(set(invs.values())) == 14
done("x.tech.do-linear-algebra-over-fp.14")

# 15: U_4(F_2), the upper unitriangular 4 x 4 matrices over F_2.
def u4_elements():
    out = []
    for bits in product(range(2), repeat=6):
        M = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        k = 0
        for i in range(4):
            for j in range(i + 1, 4):
                M[i][j] = bits[k]
                k += 1
        out.append(tuple(tuple(r) for r in M))
    return out


m4 = lambda X, Y: mat_mul(X, Y, 2)
I4 = tuple(tuple(1 if i == j else 0 for j in range(4)) for i in range(4))
U4 = (u4_elements(), m4, I4)


def elem(i, j):
    return tuple(tuple(1 if (a == b or (a, b) == (i, j)) else 0 for b in range(4)) for a in range(4))


E12, E23, E34 = elem(0, 1), elem(1, 2), elem(2, 3)
assert len(closure([E12, E23, E34], m4, I4)) == 64
assert all(len(closure([x, y], m4, I4)) < 64 for x, y in combinations(U4[0], 2))
# commutator of E12 and E23 is E13 (all three are their own inverses)
assert m4(m4(E12, E23), m4(E12, E23)) == elem(0, 2)
assert m4(m4(E23, E34), m4(E23, E34)) == elem(1, 3)
assert m4(m4(E12, elem(1, 3)), m4(E12, elem(1, 3))) == elem(0, 3)
assert len(closure([elem(0, 2), elem(1, 3), elem(0, 3)], m4, I4)) == 8
# superdiagonal entries give a homomorphism onto F_2^3
sup = lambda M: (M[0][1], M[1][2], M[2][3])
assert all(sup(m4(X, Y)) == tuple((a + b) % 2 for a, b in zip(sup(X), sup(Y))) for X in U4[0] for Y in U4[0])
homs_c2 = count_homs(U4, [E12, E23, E34], abelian(2))
assert homs_c2 == 8  # so 7 non-trivial homomorphisms onto C_2, 7 subgroups of index 2
PhiU = derived_times_powers(U4, 2)
assert len(PhiU) == 8 and all(sup(M) == (0, 0, 0) for M in PhiU)
assert 20160 % 64 == 0 and (20160 // 64) % 2 == 1  # |GL_4(F_2)| = 20160 = 2^6 * 315
assert (16 - 1) * (16 - 2) * (16 - 4) * (16 - 8) == 20160
done("x.tech.do-linear-algebra-over-fp.15")

# 16: F_p^2 : <A>; N is minimal normal exactly when A has no eigenvector, for p = 2, 3, 5.
def has_eigenvector(M, p):
    return any(apply(M, v, p) == tuple((lam * x) % p for x in v)
               for v in product(range(p), repeat=2) if v != (0, 0) for lam in range(p))


def minimal_by_brute_force(M, p):
    mul = aff_mul(p)
    e = (I2, (0, 0))
    G = list(closure([(M, (0, 0)), (I2, (1, 0)), (I2, (0, 1))], mul, e))
    inv = {g: inverse(g, mul, e) for g in G}
    for v in product(range(p), repeat=2):
        if v == (0, 0):
            continue
        line = {(I2, tuple((k * x) % p for x in v)) for k in range(p)}
        if all(mul(mul(g, h), inv[g]) in line for g in G for h in line):
            return False  # a normal subgroup of order p inside N
    return True


for p in (2, 3, 5):
    for M in gl2(p):
        assert minimal_by_brute_force(M, p) == (not has_eigenvector(M, p)), (p, M)
rot = lambda p: ((0, p - 1), (1, 0))
assert minimal_by_brute_force(rot(3), 3) and not minimal_by_brute_force(rot(5), 5)
assert apply(rot(5), (1, 2), 5) == (3, 1) == tuple((3 * x) % 5 for x in (1, 2))
assert not minimal_by_brute_force(((0, 1), (1, 0)), 2) and minimal_by_brute_force(((0, 1), (1, 1)), 2)
# the group for p = 3: order 9 * 4 = 36; for p = 2 with the order-3 matrix, A_4 (order 12)
mul3 = aff_mul(3)
assert len(closure([(rot(3), (0, 0)), (I2, (1, 0)), (I2, (0, 1))], mul3, (I2, (0, 0)))) == 36
mul2 = aff_mul(2)
G12 = list(closure([(((0, 1), (1, 1)), (0, 0)), (I2, (1, 0)), (I2, (0, 1))], mul2, (I2, (0, 0))))
assert len(G12) == 12
# (c): over F_2, two diagonal blocks B = rows (0,1), (1,1): no eigenvector, an invariant plane.
B2 = ((0, 1), (1, 1))
A4blk = tuple(tuple(B2[i % 2][j % 2] if i // 2 == j // 2 else 0 for j in range(4)) for i in range(4))
vecs4 = [v for v in product(range(2), repeat=4) if any(v)]
assert all(apply(A4blk, v, 2) != v for v in vecs4)  # over F_2 the only possible eigenvalue is 1
plane = {(a, b, 0, 0) for a in range(2) for b in range(2)}
assert all(apply(A4blk, v, 2) in plane for v in plane)
done("x.tech.do-linear-algebra-over-fp.16")


# 17 (instances): a p-group with exactly one subgroup of index p is cyclic; S_3 shows the
# p-group hypothesis is needed.
def index_p_count(G, p):
    return sum(1 for H in subgroups(G) if p * len(H) == len(G[0]))


def is_cyclic(G):
    els, mul, e = G
    return any(order(g, mul, e) == len(els) for g in els)


C9C3 = fp_group("a b", lambda a, b: [a**9, b**3, b * a * b**-1 * a**-4])
order8 = {"C8": abelian(8), "C4 x C2": abelian(4, 2), "C2^3": abelian(2, 2, 2), "D4": D4, "Q8": Q8}
order27 = {"C27": abelian(27), "C9 x C3": abelian(9, 3), "C3^3": abelian(3, 3, 3), "H27": H27, "C9 : C3": C9C3}
assert len(C9C3[0]) == 27 and not is_abelian(C9C3)
for p, family in ((2, order8), (2, order16), (3, order27)):
    for name, G in family.items():
        assert (index_p_count(G, p) == 1) == is_cyclic(G), name
assert index_p_count(S3, 2) == 1 and not is_cyclic(S3)
# Route A, in the same groups: when there is one subgroup M of index p, every element outside M
# generates G.
for p, family in ((2, order8), (2, order16), (3, order27)):
    for name, G in family.items():
        idx = [H for H in subgroups(G) if p * len(H) == len(G[0])]
        if len(idx) == 1:
            assert all(len(closure([g], *G[1:])) == len(G[0]) for g in G[0] if g not in idx[0]), name
done("x.tech.do-linear-algebra-over-fp.17")

# 18 (instances): among the groups of order p^3 for p = 2, 3, only C_p^3 has p^2 + p + 1
# subgroups of index p; the counts quoted for the others.
counts8 = {name: index_p_count(G, 2) for name, G in order8.items()}
counts27 = {name: index_p_count(G, 3) for name, G in order27.items()}
assert counts8 == {"C8": 1, "C4 x C2": 3, "C2^3": 7, "D4": 3, "Q8": 3}
assert counts27 == {"C27": 1, "C9 x C3": 4, "C3^3": 13, "H27": 4, "C9 : C3": 4}
assert len({invariant(G) for G in order27.values()}) == 5 and len({invariant(G) for G in order8.values()}) == 5
done("x.tech.do-linear-algebra-over-fp.18")


# 10: the centre of a non-abelian group of order p^3 has order p (D4, Q8, H27, C9 : C3);
# line C fails (Q8 has an element of order 4, C9 : C3 one of order 9); line F fails
# (Phi(D4) = <r^2> has order 2, so D4 / Phi(D4) has dimension 2).
def centre(G):
    els, mul, e = G
    return [z for z in els if all(mul(z, g) == mul(g, z) for g in els)]


nonab = {"D4": (D4, 2), "Q8": (Q8, 2), "H27": (H27, 3), "C9 : C3": (C9C3, 3)}
for name, (G, p) in nonab.items():
    assert not is_abelian(G) and len(G[0]) == p ** 3, name
    assert len(centre(G)) == p, name
    assert len(frattini(G)) == p, name  # so G / Phi(G) has dimension 2, never 3
assert max(order(g, Q8[1], Q8[2]) for g in Q8[0]) == 4
assert max(order(g, C9C3[1], C9C3[2]) for g in C9C3[0]) == 9
r2 = perm(4, (1, 3), (2, 4))
assert frattini(D4) == frozenset({D4[2], r2})
done("x.tech.do-linear-algebra-over-fp.10")

# 19: A_5 x A_5 needs exactly 2 generators.
S5 = perm_group([perm(5, (1, 2, 3, 4, 5)), perm(5, (1, 2))])
A5 = ([g for g in S5[0] if sign(g) == 1], pmul, S5[2])
assert len(A5[0]) == 60
for p in (2, 3, 5):
    assert len(derived_times_powers(A5, p)) == 60  # every A_5 / A_5' A_5^p is trivial
sigma, tau = perm(5, (1, 2, 3, 4, 5)), perm(5, (1, 2, 3))
assert order(sigma, pmul, A5[2]) == 5 and order(tau, pmul, A5[2]) == 3
assert len(closure([sigma, tau], pmul, A5[2])) == 60
G19 = direct(A5, A5)
assert not is_abelian(A5)  # so A_5 x A_5 is not cyclic
x19, y19 = (sigma, tau), (tau, sigma)
assert len(closure([x19, y19], *G19[1:])) == 3600
x3 = power(x19, 3, *G19[1:])
assert x3[1] == A5[2] and x3[0] != A5[2]
assert len(closure([(sigma, sigma), (tau, tau)], *G19[1:])) == 60  # the diagonal
done("x.tech.do-linear-algebra-over-fp.19")
