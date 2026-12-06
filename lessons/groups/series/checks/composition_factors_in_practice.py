"""Checks of the concrete claims in 06-composition-factors-in-practice.md.

Run from the cluster directory: python3 checks/composition_factors_in_practice.py
Plain Python; no sympy needed. Groups are permutation groups; a permutation of the
points 0, ..., m-1 is a tuple p with p[i] the image of i. Points are numbered from 0
here. Products compose right to left, as in the lesson: mul(p, q) applies q first.
Matrix groups over F_q are turned into permutation groups by their action on the
non-zero column vectors, which is faithful.

Normal subgroups are found as joins of normal closures of single elements. The number
of composition series is computed by the recursion c(1) = 1, c(G) = sum of c(M) over
the maximal normal subgroups M of G; for seven groups it is compared with a second count
of the chains with simple factors. Both counts use the same function normal_subgroups, so
the comparison checks the recursion, not that function.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, gcd, prod


# --- permutations and groups ------------------------------------------------------

def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def ident(m):
    return tuple(range(m))


def cyc(m, *cycles):
    p = list(range(m))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a] = b
    return tuple(p)


def closure(gens, m=None):
    gens = list(gens)
    if m is None:
        m = len(gens[0])
    e = ident(m)
    out, frontier = {e}, [e]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in out:
                    out.add(y)
                    nxt.append(y)
        frontier = nxt
    return frozenset(out)


def order(g):
    e, x, k = ident(len(g)), g, 1
    while x != e:
        x, k = mul(g, x), k + 1
    return k


def direct(G, H):
    """The direct product of two permutation groups, on the disjoint union of their points."""
    a, b = len(next(iter(G))), len(next(iter(H)))
    return frozenset(tuple(g) + tuple(i + a for i in h) for g in G for h in H)


def first(G, H):
    """The copy of G inside direct(G, H)."""
    a, b = len(next(iter(G))), len(next(iter(H)))
    return frozenset(tuple(g) + tuple(range(a, a + b)) for g in G)


def second(G, H):
    a, b = len(next(iter(G))), len(next(iter(H)))
    return frozenset(tuple(range(a)) + tuple(i + a for i in h) for h in H)


def conj_classes(G):
    G = list(G)
    left, out = set(G), []
    while left:
        x = next(iter(left))
        cls = frozenset(mul(mul(g, x), inv(g)) for g in G)
        out.append(cls)
        left -= cls
    return out


@lru_cache(maxsize=None)
def normal_subgroups(G):
    """All normal subgroups of the finite permutation group G."""
    m = len(next(iter(G)))
    ncl = {closure(c, m) for c in conj_classes(G)}
    found = set(ncl)
    frontier = list(found)
    while frontier:
        nxt = []
        for A in frontier:
            for B in ncl:
                if not B <= A:
                    C = closure(A | B, m)
                    if C not in found:
                        found.add(C)
                        nxt.append(C)
        frontier = nxt
    return frozenset(found)


@lru_cache(maxsize=None)
def maximal_normal(G):
    Ns = [N for N in normal_subgroups(G) if N != G]
    return frozenset(M for M in Ns if not any(M < K for K in Ns))


def is_simple(G):
    return len(G) > 1 and len(normal_subgroups(G)) == 2


def is_abelian(G):
    G = list(G)
    return all(mul(a, b) == mul(b, a) for a in G for b in G)


@lru_cache(maxsize=None)
def c(G):
    """The number of composition series of G, by the recursion over maximal normal subgroups."""
    if len(G) == 1:
        return 1
    return sum(c(M) for M in maximal_normal(G))


def all_composition_series(G):
    """Every composition series, as a tuple of subgroups from G down to 1."""
    if len(G) == 1:
        return [(G,)]
    return [(G,) + s for M in maximal_normal(G) for s in all_composition_series(M)]


def factor_label(A, B):
    """Label the simple factor A/B: 'C<p>' for prime order p, otherwise 'S<order>'."""
    n = len(A) // len(B)
    if all(n % d for d in range(2, n)) and n > 1:
        return f"C{n}"
    return f"S{n}"


def factors_of(series):
    return [factor_label(series[i], series[i + 1]) for i in range(len(series) - 1)]


def composition_factors(G):
    """The composition factors of G (as a sorted list of labels), from one composition series."""
    s = [G]
    while len(s[-1]) > 1:
        s.append(next(iter(maximal_normal(s[-1]))))
    return sorted(factors_of(s))


def subnormal_subgroups(G):
    out, frontier = {G}, [G]
    while frontier:
        nxt = []
        for H in frontier:
            for N in normal_subgroups(H):
                if N not in out:
                    out.add(N)
                    nxt.append(N)
        frontier = nxt
    return out


def is_chain(sets):
    sets = sorted(sets, key=len)
    return all(a <= b for a, b in zip(sets, sets[1:]))


def centre(G):
    return frozenset(z for z in G if all(mul(z, g) == mul(g, z) for g in G))


def elements_of_order(G, k):
    return [g for g in G if order(g) == k]


def done(unit):
    print("ok", unit)


# --- standard groups --------------------------------------------------------------

def cyclic(n):
    return closure([cyc(n, list(range(n)))], n) if n > 1 else frozenset([(0,)])


def sym(n):
    if n == 1:
        return frozenset([(0,)])
    if n == 2:
        return closure([cyc(2, [0, 1])], 2)
    return closure([cyc(n, list(range(n))), cyc(n, [0, 1])], n)


def alt(n):
    S = sym(n)
    def even(p):
        seen, sign = set(), 1
        for i in range(len(p)):
            if i in seen:
                continue
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j, length = p[j], length + 1
            sign *= (-1) ** (length - 1)
        return sign == 1
    return frozenset(p for p in S if even(p))


def dihedral(n):
    """D_n of order 2n; D_1 = C_2 and D_2 = V_4, acting on 2n points (its regular action)."""
    return metacyclic(n, 2, n - 1 if n > 1 else 0)


def metacyclic(n, m, r):
    """Z_n x| Z_m with b a b^-1 = a^r (r^m = 1 mod n), as its left regular permutation group."""
    assert pow(r, m, n) == 1 % n
    els = [(a, b) for a in range(n) for b in range(m)]
    idx = {x: i for i, x in enumerate(els)}
    def mult(x, y):
        return ((x[0] + pow(r, x[1], n) * y[0]) % n, (x[1] + y[1]) % m)
    gens = [tuple(idx[mult(g, x)] for x in els) for g in ((1 % n, 0), (0, 1 % m))]
    return closure(gens, len(els))


def elementary(p, n):
    """C_p^n as a direct product of n copies of C_p."""
    G = cyclic(p)
    for _ in range(n - 1):
        G = direct(G, cyclic(p))
    return G


def abelian(*ns):
    G = cyclic(ns[0])
    for k in ns[1:]:
        G = direct(G, cyclic(k))
    return G


# matrices over a finite field, acting on non-zero column vectors

def field(q):
    if q in (2, 3, 5, 7):
        return list(range(q)), (lambda a, b: (a + b) % q), (lambda a, b: (a * b) % q)
    assert q == 4   # F_4 = {0, 1, w, w + 1} as 0, 1, 2, 3, with w^2 = w + 1
    add = lambda a, b: a ^ b
    def mult(a, b):
        out = 0
        for i in range(2):
            if (b >> i) & 1:
                out ^= a << i
        if out & 4:
            out ^= 0b111
        return out
    return [0, 1, 2, 3], add, mult


def matrix_group(q, pred):
    F, add, mult = field(q)
    vecs = [v for v in product(F, repeat=2) if v != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}
    out = {}
    for a, b, cc, d in product(F, repeat=4):
        det = add(mult(a, d), mult(b, cc)) if q in (2, 4) else (a * d - b * cc) % q
        if det == 0 or not pred(det):
            continue
        perm = tuple(idx[(add(mult(a, v[0]), mult(b, v[1])), add(mult(cc, v[0]), mult(d, v[1])))] for v in vecs)
        out[perm] = (a, b, cc, d)
    return frozenset(out), out


def GL(q):
    return matrix_group(q, lambda det: True)


def SL(q):
    return matrix_group(q, lambda det: det == 1)


# --- grp.series.pair-s4-and-sl2-f3 -----------------------------------------------
S4, A4, V4 = sym(4), alt(4), closure([cyc(4, [0, 1], [2, 3]), cyc(4, [0, 2], [1, 3])], 4)
assert len(S4) == 24 and len(A4) == 12 and len(V4) == 4
assert normal_subgroups(S4) == {frozenset([ident(4)]), V4, A4, S4}
assert maximal_normal(S4) == {A4} and maximal_normal(A4) == {V4}
assert c(S4) == 3
series_S4 = all_composition_series(S4)
assert len(series_S4) == 3 and all(factors_of(s) == ["C2", "C3", "C2", "C2"] for s in series_S4)
assert len({s[3] for s in series_S4}) == 3                       # three different terms of order 2
assert all(s[3] not in normal_subgroups(S4) for s in series_S4)  # none of them normal in S_4
SL3, SL3_mat = SL(3)
assert len(SL3) == 24
orders_SL3 = sorted(order(g) for g in SL3)
assert orders_SL3.count(1) == 1 and orders_SL3.count(2) == 1 and orders_SL3.count(3) == 8
assert orders_SL3.count(4) == 6 and orders_SL3.count(6) == 8
minus_I = next(g for g in SL3 if SL3_mat[g] == (2, 0, 0, 2))
assert elements_of_order(SL3, 2) == [minus_I]
# no subgroup of index 2: it would contain the 8 elements of order 3, -I (a square), and their 8 products
assert {mul(minus_I, x) for x in elements_of_order(SL3, 3)} == set(elements_of_order(SL3, 6))
# the trace sorts the 24 matrices: trace 0 gives order 4, trace 2 gives g^3 = I, trace 1 gives g^3 = -I
trace = lambda g: (SL3_mat[g][0] + SL3_mat[g][3]) % 3
assert sorted(order(g) for g in SL3 if trace(g) == 0) == [4] * 6
assert sorted(order(g) for g in SL3 if trace(g) == 2) == [1] + [3] * 8
assert sorted(order(g) for g in SL3 if trace(g) == 1) == [2] + [6] * 8
assert all(trace(mul(minus_I, g)) == (-trace(g)) % 3 for g in SL3)
Q = frozenset(g for g in SL3 if order(g) in (1, 2, 4))
assert len(Q) == 8 and closure(Q) == Q and not is_abelian(Q)
Z = frozenset([ident(len(minus_I)), minus_I])
assert centre(SL3) == Z
assert normal_subgroups(SL3) == {frozenset([ident(len(minus_I))]), Z, Q, SL3}
assert maximal_normal(SL3) == {Q} and c(Q) == 3 and c(SL3) == 3
series_SL3 = all_composition_series(SL3)
assert all(factors_of(s) == ["C3", "C2", "C2", "C2"] for s in series_SL3)
assert all(s[3] == Z for s in series_SL3) and len({s[2] for s in series_SL3}) == 3
assert all(len(s[2]) == 4 and closure([g for g in s[2] if order(g) == 4][:1]) == s[2] for s in series_SL3)
assert composition_factors(S4) == composition_factors(SL3) == ["C2", "C2", "C2", "C3"]
assert len(elements_of_order(S4, 2)) == 9
done("grp.series.pair-s4-and-sl2-f3")

# --- grp.series.composition-factors-of-symmetric-groups (instances n <= 6) ----------
expected = {1: [], 2: ["C2"], 3: ["C2", "C3"], 4: ["C2", "C2", "C2", "C3"], 5: ["C2", "S60"], 6: ["C2", "S360"]}
counts = {1: 1, 2: 1, 3: 1, 4: 3, 5: 1, 6: 1}
for n in range(1, 7):
    Sn, An = sym(n), alt(n)
    assert len(Sn) == factorial(n)
    assert composition_factors(Sn) == expected[n], n
    assert c(Sn) == counts[n], n
    if n >= 5:
        assert maximal_normal(Sn) == {An} and is_simple(An)
        assert normal_subgroups(Sn) == {frozenset([ident(n)]), An, Sn}
        assert len(centre(Sn)) == 1 and not is_abelian(An)
alt_expected = {1: [], 2: [], 3: ["C3"], 4: ["C2", "C2", "C3"], 5: ["S60"], 6: ["S360"]}
for n in range(1, 7):
    assert composition_factors(alt(n)) == alt_expected[n]
assert [c(alt(n)) for n in range(1, 7)] == [1, 1, 1, 3, 1, 1]
done("grp.series.composition-factors-of-symmetric-groups (instances n <= 6 only)")

# --- grp.series.composition-factors-of-abelian-and-dihedral-groups (instances) ------
def prime_factors(n):
    out, p = [], 2
    while n > 1:
        while n % p == 0:
            out.append(f"C{p}")
            n //= p
        p += 1
    return sorted(out)


for n in range(1, 16):
    assert composition_factors(dihedral(n)) == sorted(prime_factors(n) + ["C2"]), n
for (n, m, r) in ((3, 4, 2), (5, 4, 2), (7, 3, 2), (9, 2, 8), (7, 6, 3), (13, 3, 3), (5, 4, 4)):
    assert composition_factors(metacyclic(n, m, r)) == prime_factors(n * m)
for ns in ((2, 2, 2), (4, 2), (6, 2), (3, 3), (2, 6, 3)):
    assert composition_factors(abelian(*ns)) == prime_factors(prod(ns))
done("grp.series.composition-factors-of-abelian-and-dihedral-groups (instances only)")

# --- grp.series.counting-composition-series (instances) ----------------------------
def flags(p, n):
    return prod((p ** i - 1) // (p - 1) for i in range(1, n + 1))


for p, n in ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2), (7, 2)):
    assert c(elementary(p, n)) == flags(p, n), (p, n)
assert [flags(2, n) for n in range(1, 6)] == [1, 3, 21, 315, 9765] and flags(3, 3) == 52
# the order of GL_n(F_p) divided by the order of the upper triangular group
for p, n in ((2, 2), (2, 3), (3, 2), (3, 3), (5, 3)):
    gl = prod(p ** n - p ** i for i in range(n))
    borel = (p - 1) ** n * p ** (n * (n - 1) // 2)
    assert gl % borel == 0 and gl // borel == flags(p, n)
# coprime direct products: c(A x B) = binom(l(A) + l(B), l(A)) c(A) c(B)
def length(G):
    return len(composition_factors(G))


for A, B in ((V4, cyclic(3)), (sym(3), cyclic(5)), (A4, cyclic(5)), (S4, cyclic(5)), (alt(5), cyclic(7)),
             (cyclic(4), cyclic(9)), (elementary(2, 3), cyclic(3)), (dihedral(4), metacyclic(7, 3, 2))):
    assert gcd(len(A), len(B)) == 1
    G = direct(A, B)
    assert c(G) == comb(length(A) + length(B), length(A)) * c(A) * c(B)
assert c(direct(V4, cyclic(3))) == 9 and c(direct(A4, cyclic(5))) == 12 and c(direct(S4, cyclic(5))) == 15
assert c(direct(alt(5), cyclic(7))) == 2
# the recursion agrees with a direct listing of all chains with simple factors, on small groups
def chains(G):
    """All chains G = G_0 > G_1 > ... > 1 with each G_{i+1} normal in G_i and G_i / G_{i+1} simple, by brute force."""
    if len(G) == 1:
        return 1
    total = 0
    for N in normal_subgroups(G):
        if N != G:
            quotient_normals = [K for K in normal_subgroups(G) if N <= K]
            if len(quotient_normals) == 2:        # only N and G: G/N is simple
                total += chains(N)
    return total


for G in (S4, SL3, dihedral(4), dihedral(6), elementary(2, 3), abelian(4, 2), A4):
    assert chains(G) == c(G) == len(all_composition_series(G))
done("grp.series.counting-composition-series (instances only)")

# --- grp.series.unique-composition-series (instances) ------------------------------
catalogue = {
    "C1": cyclic(1), "C2": cyclic(2), "C3": cyclic(3), "C4": cyclic(4), "V4": V4, "C5": cyclic(5),
    "C6": cyclic(6), "S3": sym(3), "C7": cyclic(7), "C8": cyclic(8), "C4xC2": abelian(4, 2),
    "C2^3": elementary(2, 3), "D4": dihedral(4), "Q8": Q, "C9": cyclic(9), "C3xC3": elementary(3, 2),
    "C10": cyclic(10), "D5": dihedral(5), "C11": cyclic(11), "C12": cyclic(12), "C6xC2": abelian(6, 2),
    "A4": A4, "D6": dihedral(6), "Dic3": metacyclic(3, 4, 2),
}
assert [len(G) for G in catalogue.values()] == [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11,
                                                12, 12, 12, 12, 12]
extra = {"S4": S4, "SL2(F3)": SL3, "D9": dihedral(9), "F20": metacyclic(5, 4, 2), "S5": sym(5),
         "A5": alt(5), "C3xS3": direct(cyclic(3), sym(3)), "C3^2:C2": None}
# the generalised dihedral group of order 18: C3 x C3 with an element inverting it
gd = direct(cyclic(3), cyclic(3))
inv_map = tuple([0, 2, 1, 3, 5, 4])
extra["C3^2:C2"] = closure(list(gd) + [inv_map], 6)
assert len(extra["C3^2:C2"]) == 18
for name, G in list(catalogue.items()) + list(extra.items()):
    unique = c(G) == 1
    assert unique == is_chain(subnormal_subgroups(G)), name
    if unique:
        (s,) = all_composition_series(G)
        assert set(s) == subnormal_subgroups(G), name
        assert all(len(maximal_normal(T)) == 1 for T in s[:-1]), name
    # (b): unique iff G = 1, or one maximal normal subgroup M with c(M) = 1
    assert unique == (len(G) == 1 or (len(maximal_normal(G)) == 1 and c(next(iter(maximal_normal(G)))) == 1))
assert c(dihedral(9)) == 1 and c(metacyclic(5, 4, 2)) == 1 and c(sym(3)) == 1
done("grp.series.unique-composition-series (instances only)")

# --- grp.series.groups-with-given-small-factors (instances) -----------------------
# for p < q, the non-abelian group C_q x| C_p exists exactly when p divides q - 1
for p, q in ((2, 3), (2, 5), (3, 5), (3, 7), (2, 7), (5, 11), (3, 11)):
    rs = [r for r in range(2, q) if pow(r, p, q) == 1]
    assert bool(rs) == ((q - 1) % p == 0)
    for r in rs:
        G = metacyclic(q, p, r)
        assert not is_abelian(G) and composition_factors(G) == sorted([f"C{p}", f"C{q}"])
        # every r of order p gives the same group: r is a power of the first one
        assert any(pow(rs[0], k, q) == r for k in range(1, p))
assert all(composition_factors(catalogue[k]) == ["C2", "C2", "C3"] for k in ("C12", "C6xC2", "A4", "D6", "Dic3"))
assert not is_abelian(catalogue["Dic3"]) and len(elements_of_order(catalogue["Dic3"], 2)) == 1
done("grp.series.groups-with-given-small-factors (instances only)")

# --- grp.series.eg-flags-in-c2-cubed ----------------------------------------------
E = elementary(2, 3)
subs = {closure([a, b], len(next(iter(E)))) for a in E for b in E}
lines = [H for H in subs if len(H) == 2]
planes = [H for H in subs if len(H) == 4]
assert len(lines) == 7 and len(planes) == 7 and len(subs | {E}) == 16  # 1, 7 lines, 7 planes, E
assert all(sum(L <= P for L in lines) == 3 for P in planes)
assert all(sum(L <= P for P in planes) == 3 for L in lines)
assert maximal_normal(E) == set(planes) and c(E) == 21 == 7 * 3
GL23 = prod(2 ** 3 - 2 ** i for i in range(3))
assert GL23 == 168 and GL23 // 2 ** 3 == 21              # the triangular group of GL_3(F_2) has order 8
series_E = all_composition_series(E)
assert len(series_E) == 21 and len({(s[1], s[2]) for s in series_E}) == 21
done("grp.series.eg-flags-in-c2-cubed")

# --- grp.series.eg-three-groups-with-factors-c2-and-a5 ----------------------------
A5, S5 = alt(5), sym(5)
A5xC2 = direct(A5, cyclic(2))
SL5, SL5_mat = SL(5)
assert len(A5xC2) == len(S5) == len(SL5) == 120
for G in (A5xC2, S5, SL5):
    assert composition_factors(G) == ["C2", "S60"]
assert len(normal_subgroups(A5xC2)) == 4 and c(A5xC2) == 2
assert sorted(factors_of(s) for s in all_composition_series(A5xC2)) == [["C2", "S60"], ["S60", "C2"]]
assert c(S5) == 1 and factors_of(all_composition_series(S5)[0]) == ["C2", "S60"]
Z5 = centre(SL5)
assert len(Z5) == 2 and normal_subgroups(SL5) == {frozenset([ident(24)]), Z5, SL5}
assert c(SL5) == 1 and factors_of(all_composition_series(SL5)[0]) == ["S60", "C2"]
assert len(elements_of_order(SL5, 2)) == 1 and len(centre(S5)) == 1 and len(centre(A5xC2)) == 2
assert len(elements_of_order(A5xC2, 2)) == 31 and len(elements_of_order(S5, 2)) == 25
# SL_2(F_5) / Z is simple: Z is a maximal normal subgroup
assert maximal_normal(SL5) == {Z5}
# grp.series.eg-three-groups-with-factors-c2-and-a5: the matrices of SL_2(F_5) commuting with
# [[1,1],[0,1]] and [[1,0],[1,1]] are the scalar matrices +-I, which form the centre
_inv5 = {m: g for g, m in SL5_mat.items()}
_u, _l = _inv5[(1, 1, 0, 1)], _inv5[(1, 0, 1, 1)]
_comm = frozenset(g for g in SL5 if mul(g, _u) == mul(_u, g) and mul(g, _l) == mul(_l, g))
assert _comm == Z5 and {SL5_mat[z] for z in Z5} == {(1, 0, 0, 1), (4, 0, 0, 4)}
done("grp.series.eg-three-groups-with-factors-c2-and-a5")

# --- grp.series.false-sn-an-is-always-a-composition-series ------------------------
assert len(alt(2)) == 1 and len(alt(1)) == 1
assert not is_simple(A4) and V4 in normal_subgroups(A4)
assert is_simple(alt(3)) and all(is_simple(alt(n)) for n in (5, 6))
done("grp.series.false-sn-an-is-always-a-composition-series")

# --- grp.series.false-same-order-same-composition-factors -------------------------
assert composition_factors(cyclic(60)) == ["C2", "C2", "C3", "C5"] and composition_factors(A5) == ["S60"]
assert is_simple(A5) and not is_abelian(A5)
done("grp.series.false-same-order-same-composition-factors (the witness; minimality is an argument)")

# --- grp.series.false-unique-composition-series-implies-cyclic --------------------
assert c(sym(3)) == 1 and not is_abelian(sym(3))
small = [k for k, G in catalogue.items() if len(G) < 6]
assert [k for k in small if c(catalogue[k]) == 1] == ["C1", "C2", "C3", "C4", "C5"]
assert c(V4) == 3
# abelian groups with exactly one composition series are cyclic of prime power order (instances)
for ns in ((2,), (4,), (8,), (9,), (6,), (4, 2), (2, 2), (12,), (3, 3)):
    G = abelian(*ns)
    is_cyclic_prime_power = len(ns) == 1 and len(set(prime_factors(ns[0]))) <= 1
    assert (c(G) == 1) == is_cyclic_prime_power
done("grp.series.false-unique-composition-series-implies-cyclic")

# --- grp.series.false-same-factors-same-number-of-series --------------------------
assert c(cyclic(4)) == 1 and c(V4) == 3
assert c(cyclic(12)) == 3 and c(dihedral(6)) == 4
done("grp.series.false-same-factors-same-number-of-series")

# --- grp.series.false-count-multiplies-over-direct-products -----------------------
assert c(V4) == 3 != comb(2, 1) * c(cyclic(2)) * c(cyclic(2))
D6 = dihedral(6)
assert c(direct(sym(3), cyclic(2))) == 4 != comb(3, 1) * c(sym(3)) * c(cyclic(2))
SxS = direct(sym(3), sym(3))
assert c(SxS) == 14 and comb(4, 2) * c(sym(3)) ** 2 == 6
assert sorted(c(M) for M in maximal_normal(SxS)) == [4, 5, 5]
done("grp.series.false-count-multiplies-over-direct-products")

# --- the exercises ---------------------------------------------------------------
# 01: composition factors
Dic3 = catalogue["Dic3"]
GL2, GL2_mat = GL(2)
assert len(GL2) == 6 and not is_abelian(GL2)
assert composition_factors(Dic3) == ["C2", "C2", "C3"]
assert composition_factors(GL2) == ["C2", "C3"]
S4xC2 = direct(S4, cyclic(2))
assert composition_factors(S4xC2) == ["C2", "C2", "C2", "C2", "C3"]
A5xS3 = direct(A5, sym(3))
assert composition_factors(A5xS3) == ["C2", "C3", "S60"]
done("x.grp.series.composition-factors-in-practice.01")

# 02: GL_2(F_4)
GL4, GL4_mat = GL(4)
SL4, _ = SL(4)
assert len(GL4) == 180 == (16 - 1) * (16 - 4) and len(SL4) == 60
assert is_simple(SL4) and not is_abelian(SL4)
Z4 = centre(GL4)
assert len(Z4) == 3 and all(GL4_mat[z][1] == GL4_mat[z][2] == 0 and GL4_mat[z][0] == GL4_mat[z][3] for z in Z4)
assert len(centre(SL4)) == 1
assert len(Z4 & SL4) == 1 and SL4 in normal_subgroups(GL4) and Z4 in normal_subgroups(GL4)
assert composition_factors(GL4) == ["C3", "S60"] and c(GL4) == 2
assert normal_subgroups(GL4) == {frozenset([ident(15)]), Z4, SL4, GL4}
done("x.grp.series.composition-factors-in-practice.02")

# 03: counts for the groups of orders 8 and 12, and which series are normal series
table = {k: c(catalogue[k]) for k in ("C8", "C4xC2", "C2^3", "D4", "Q8", "C12", "C6xC2", "A4", "D6", "Dic3")}
assert table == {"C8": 1, "C4xC2": 5, "C2^3": 21, "D4": 7, "Q8": 3, "C12": 3, "C6xC2": 9, "A4": 3, "D6": 4,
                 "Dic3": 2}
assert [k for k, v in table.items() if v == 1] == ["C8"]
def normal_series_count(G):
    Ns = normal_subgroups(G)
    return sum(all(T in Ns for T in s) for s in all_composition_series(G))


assert {k: normal_series_count(catalogue[k]) for k in ("C12", "C6xC2", "A4", "D6", "Dic3")} == \
    {"C12": 3, "C6xC2": 9, "A4": 0, "D6": 4, "Dic3": 2}
assert [c(catalogue[k]) for k in ("C1", "C2", "C3", "C4", "V4", "C5", "C6", "S3", "C7", "C9", "C3xC3", "C10",
                                   "D5", "C11")] == [1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 4, 2, 1, 1]
done("x.grp.series.composition-factors-in-practice.03")

# 04: c(C_{p^2} x C_p) = 2p + 1 (instances p = 2, 3, 5)
for p in (2, 3, 5):
    G = abelian(p * p, p)
    assert c(G) == 2 * p + 1
    assert len(maximal_normal(G)) == p + 1
done("x.grp.series.composition-factors-in-practice.04 (instances p = 2, 3, 5 only)")

# 05: true or false
A4_subgroup_orders = {len(closure([a, b], 4)) for a in A4 for b in A4}
assert 6 not in A4_subgroup_orders and composition_factors(A4) == ["C2", "C2", "C3"]
D4_in_S4 = closure([cyc(4, [0, 1, 2, 3]), cyc(4, [1, 3])], 4)
assert len(D4_in_S4) == 8 and c(D4_in_S4) == 7 > c(S4) == 3
assert c(alt(5)) == 1 and c(S5) == 1
for G, H in ((cyclic(2), cyclic(3)), (sym(3), cyclic(2)), (A5, cyclic(2)), (cyclic(4), cyclic(9))):
    assert c(direct(G, H)) >= 2
done("x.grp.series.composition-factors-in-practice.05 (instances of (c) and (d) only)")

# 06: (a) the least order of two non-isomorphic groups with the same factors and the same count
by_order = {}
for k, G in catalogue.items():
    by_order.setdefault(len(G), []).append((k, c(G)))
pairs = [(n, a, b) for n, lst in by_order.items() for (a, x), (b, y) in combinations(lst, 2) if x == y]
assert pairs == [(12, "C12", "A4")]
# (b) the least order of a non-abelian group with exactly one composition series of length 3
assert [k for k, G in catalogue.items() if not is_abelian(G) and length(G) == 3 and c(G) == 1] == []
order18 = {"D9": dihedral(9), "C3xS3": extra["C3xS3"], "C3^2:C2": extra["C3^2:C2"]}
assert {k: c(G) for k, G in order18.items()} == {"D9": 1, "C3xS3": 5, "C3^2:C2": 4}
assert all(len(G) == 18 and not is_abelian(G) and length(G) == 3 for G in order18.values())
assert c(extra["F20"]) == 1 and len(extra["F20"]) == 20
done("x.grp.series.composition-factors-in-practice.06")

# 07: A_4 has one maximal and one minimal normal subgroup and three composition series
minimal = [N for N in normal_subgroups(A4) if len(N) > 1 and not any(1 < len(K) < len(N) and K < N
                                                                       for K in normal_subgroups(A4))]
assert minimal == [V4] and maximal_normal(A4) == {V4} and c(A4) == 3
# Where else: among all groups of order at most 12, those with exactly one maximal normal
# subgroup and more than one composition series are A_4 and Dic_3; A_4 alone also has
# exactly one minimal normal subgroup, and Dic_3 has two (of orders 3 and 2)
def minimal_normal(G):
    ns = normal_subgroups(G)
    return [N for N in ns if len(N) > 1 and not any(1 < len(K) < len(N) and K < N for K in ns)]


top_only_fails = [k for k, G in catalogue.items() if len(maximal_normal(G)) == 1 and c(G) > 1]
assert top_only_fails == ["A4", "Dic3"]
assert len(minimal_normal(A4)) == 1
assert sorted(len(N) for N in minimal_normal(catalogue["Dic3"])) == [2, 3]
done("x.grp.series.composition-factors-in-practice.07")

# 08: groups with factors C_p, C_p (instances p = 2, 3)
assert c(cyclic(4)) == 1 and c(V4) == 3 and c(cyclic(9)) == 1 and c(elementary(3, 2)) == 4
done("x.grp.series.composition-factors-in-practice.08 (instances only)")

# 09: S_3 has no normal subgroup of order 2
assert all(len(N) != 2 for N in normal_subgroups(sym(3)))
done("x.grp.series.composition-factors-in-practice.09")

# 12: the count for D_n: c(D_n) = c(C_n) + 2 c(D_{n/2}) for n even, c(C_n) for n odd
def cC(n):
    exps, p, m = [], 2, n
    while m > 1:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if e:
            exps.append(e)
        p += 1
    return factorial(sum(exps)) // prod(factorial(e) for e in exps)


def cD(n):
    return cC(n) + 2 * cD(n // 2) if n % 2 == 0 else cC(n)


for n in range(1, 21):
    assert c(dihedral(n)) == cD(n), n
    a, mo = 0, n
    while mo % 2 == 0:
        mo, a = mo // 2, a + 1
    k = len(prime_factors(mo))
    assert cD(n) == cC(mo) * sum(2 ** (a - j) * comb(j + k, k) for j in range(a + 1))
assert [cD(n) for n in (1, 2, 3, 4, 6, 8, 12, 16)] == [1, 3, 1, 7, 4, 15, 11, 31]
done("x.grp.series.composition-factors-in-practice.12 (instances n <= 20 only)")

# 13: S_n x C_2 has four composition series (instance n = 5)
G13 = direct(S5, cyclic(2))
assert len(maximal_normal(G13)) == 3 and c(G13) == 4
assert sorted(len(M) for M in maximal_normal(G13)) == [120, 120, 120]
assert c(direct(A5, cyclic(2))) == 2
done("x.grp.series.composition-factors-in-practice.13 (instance n = 5 only)")

# 14: facts about A_5 used in the solution
assert len(elements_of_order(A5, 5)) == 24 and len(elements_of_order(A5, 3)) == 20
assert closure([cyc(5, [0, 1, 2, 3, 4]), cyc(5, [0, 1, 2])], 5) == A5
assert len(centre(A5)) == 1 and 24 * 20 == 480 < 3600
assert not elements_of_order(A5, 15)
done("x.grp.series.composition-factors-in-practice.14 (the facts about A_5 only)")

# 15: counts
assert c(elementary(2, 3)) == 21 and c(elementary(3, 2)) == 4 and c(elementary(2, 4)) == 315
assert c(elementary(5, 3)) == 186 == 1 * 6 * 31
assert c(abelian(10, 10)) == 108 == comb(4, 2) * 3 * 6
assert c(abelian(6, 2)) == 9
done("x.grp.series.composition-factors-in-practice.15")
