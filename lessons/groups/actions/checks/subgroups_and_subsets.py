"""Checks of the concrete claims in 07-subgroups-and-subsets.md.

Run from the cluster directory: python3 checks/subgroups_and_subsets.py
Needs sympy only for the symbolic checks of the infinite witnesses.

A permutation of n points is a tuple p with p[i] the image of i. Points are numbered from 0 here
and from 1 in the lesson; `cyc` takes the lesson's cycles, written with points 1..n.
`mul(a, b)` is the lesson's product ab: apply b first, then a.
A finite group is handled as a frozenset of elements together with its multiplication.
"""
from itertools import combinations
from math import comb, factorial, gcd

import sympy


def done(unit):
    print("ok", unit)


# --- permutations ------------------------------------------------------------------
def ident(n):
    return tuple(range(n))


def cyc(n, *cycles):
    """The permutation of n points with the given cycles, written with points 1..n as in the lesson."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def mul(*ps):
    """The lesson's product p1 p2 ... pk: apply pk first and p1 last."""
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[i] for i in out)
    return out


def inv(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x] = i
    return tuple(q)


def cycle_type(p):
    seen, lengths = set(), []
    for i in range(len(p)):
        if i not in seen:
            k, j = 0, i
            while j not in seen:
                seen.add(j)
                j = p[j]
                k += 1
            lengths.append(k)
    return tuple(sorted(lengths))


def sign(p):
    return (-1) ** sum(k - 1 for k in cycle_type(p))


def closure(gens, n):
    e = ident(n)
    seen, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return frozenset(seen)


def all_subgroups(G):
    """Every subgroup of the finite permutation group G."""
    n = len(next(iter(G)))
    trivial = closure([], n)
    gens_of = {trivial: []}
    frontier = [trivial]
    while frontier:
        H = frontier.pop()
        covered = set(H)
        for g in G:
            if g in covered:
                continue
            covered |= {mul(h, g) for h in H}
            K = closure(gens_of[H] + [g], n)
            if K not in gens_of:
                gens_of[K] = gens_of[H] + [g]
                frontier.append(K)
    return set(gens_of)


def conj(H, g):
    """g H g^{-1}."""
    gi = inv(g)
    return frozenset(mul(g, h, gi) for h in H)


def normaliser(G, H):
    return frozenset(g for g in G if conj(H, g) == H)


def centraliser(G, H):
    return frozenset(g for g in G if all(mul(g, h) == mul(h, g) for h in H))


def is_normal(G, H):
    return normaliser(G, H) == G


def conjugates(G, H):
    return {conj(H, g) for g in G}


def orbits_on_subgroups(G, subs):
    left, out = set(subs), []
    while left:
        H = left.pop()
        orb = conjugates(G, H)
        assert orb <= subs
        left -= orb
        out.append(orb)
    return out


def ltrans(g, S):
    """The left translate gS."""
    return frozenset(mul(g, s) for s in S)


def S(n):
    return closure([cyc(n, list(range(1, n + 1))), cyc(n, [1, 2])], n)


def A(n):
    return frozenset(p for p in S(n) if sign(p) == 1)


def gen(n, *perms):
    return closure(list(perms), n)


S3, S4, A4 = S(3), S(4), A(4)
e3, e4 = ident(3), ident(4)


def general_statements(G, name):
    """The statements of conjugation-on-subgroups and number-of-conjugates, tested on one finite group.

    These are instances only: they do not earn the mark `script` for the general statements."""
    subs = all_subgroups(G)
    for H in subs:
        N = normaliser(G, H)
        assert H <= N
        conjs = conjugates(G, H)
        assert all(len(K) == len(H) and K in subs for K in conjs)
        assert len(conjs) * len(N) == len(G)
        assert (len(G) // len(H)) % len(conjs) == 0
        assert (len(conjs) == 1) == is_normal(G, H)
        for a in G:
            assert normaliser(G, conj(H, a)) == conj(N, a)
    return subs


# --- the general statements, on small groups (instances only) ----------------------
for G, name in [(S3, "S3"), (A4, "A4"), (S4, "S4")]:
    general_statements(G, name)
# the subset theorem, on all subsets of S_3 of every size, and on the 3-subsets of A_4
for G, ks in [(S3, range(1, 7)), (A4, [3, 4])]:
    for k in ks:
        for Sub in combinations(sorted(G), k):
            Sub = frozenset(Sub)
            K = frozenset(g for g in G if ltrans(g, Sub) == Sub)
            assert k % len(K) == 0
            for s in Sub:
                assert frozenset(mul(x, s) for x in K) <= Sub
                assert K <= frozenset(mul(t, inv(s)) for t in Sub)
            if len(K) == k:
                s = next(iter(Sub))
                assert Sub == frozenset(mul(x, s) for x in K)
# union-of-conjugates and cosets-fixed-by-a-subgroup, on every pair of subgroups of S_3, A_4 and S_4
for G in (S3, A4, S4):
    subs = all_subgroups(G)
    for H in subs:
        if H != G:
            union = frozenset().union(*conjugates(G, H))
            assert len(union) <= len(G) - len(G) // len(H) + 1 < len(G)
        cosets = {ltrans(a, H) for a in G}
        N = normaliser(G, H)
        for K in subs:
            for C in cosets:
                a = next(iter(C))
                fixed = all(ltrans(k, C) == C for k in K)
                assert fixed == (conj(K, inv(a)) <= H)
        fixedH = {C for C in cosets if all(ltrans(k, C) == C for k in H)}
        assert fixedH == {C for C in cosets if C <= N} and len(fixedH) == len(N) // len(H)
print("instances of the general statements: S3, A4, S4 ; subsets of S3 and A4; fixed cosets; unions of conjugates")

# --- grp.actions.pair-s3-and-a4-on-subgroups ----------------------------------------
subs3 = all_subgroups(S3)
assert len(subs3) == 6
t12, t13, t23 = (gen(3, cyc(3, [a, b])) for a, b in [(1, 2), (1, 3), (2, 3)])
A3 = gen(3, cyc(3, [1, 2, 3]))
assert subs3 == {frozenset([e3]), t12, t13, t23, A3, S3}
orbs = orbits_on_subgroups(S3, subs3)
assert sorted(len(o) for o in orbs) == [1, 1, 1, 3]
assert {t12, t13, t23} in orbs
# conjugating <(1 2)> by (1 3) and by (2 3)
assert conj(t12, cyc(3, [1, 3])) == t23 and conj(t12, cyc(3, [2, 3])) == t13
# the four elements outside <(1 2)> send (1 2) to (2 3), (2 3), (1 3), (1 3)
t12e = cyc(3, [1, 2])
assert mul(cyc(3, [1, 3]), t12e, inv(cyc(3, [1, 3]))) == cyc(3, [2, 3])
assert mul(cyc(3, [1, 2, 3]), t12e, inv(cyc(3, [1, 2, 3]))) == cyc(3, [2, 3])
assert mul(cyc(3, [2, 3]), t12e, inv(cyc(3, [2, 3]))) == cyc(3, [1, 3])
assert mul(cyc(3, [1, 3, 2]), t12e, inv(cyc(3, [1, 3, 2]))) == cyc(3, [1, 3])
for T in (t12, t13, t23):
    assert normaliser(S3, T) == T
for T in (frozenset([e3]), A3, S3):
    assert normaliser(S3, T) == S3

subs4 = all_subgroups(A4)
assert len(subs4) == 10
V = frozenset([e4, cyc(4, [1, 2], [3, 4]), cyc(4, [1, 3], [2, 4]), cyc(4, [1, 4], [2, 3])])
assert sorted(len(H) for H in subs4) == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12]
orbs = orbits_on_subgroups(A4, subs4)
assert sorted(len(o) for o in orbs) == [1, 1, 1, 3, 4]
u = gen(4, cyc(4, [1, 2], [3, 4]))
c = gen(4, cyc(4, [1, 2, 3]))
t = cyc(4, [1, 2, 3])
assert conj(u, t) == gen(4, cyc(4, [1, 4], [2, 3]))
assert conj(conj(u, t), t) == gen(4, cyc(4, [1, 3], [2, 4]))
assert normaliser(A4, u) == V and len(conjugates(A4, u)) == 3
assert normaliser(A4, c) == c and len(conjugates(A4, c)) == 4
# conjugating <(1 2 3)> by the three elements of V other than e gives the subgroups fixing 3, 2, 1
fixed = {}
for x in V - {e4}:
    K = conj(c, x)
    (pt,) = [i for i in range(4) if all(k[i] == i for k in K)]
    fixed[x] = pt + 1
assert sorted(fixed.values()) == [1, 2, 3]
assert conj(c, cyc(4, [1, 2], [3, 4])) == gen(4, cyc(4, [1, 2, 4]))
assert cyc(4, [2, 1, 4]) == cyc(4, [1, 4, 2]) and inv(cyc(4, [1, 4, 2])) == cyc(4, [1, 2, 4])
assert normaliser(A4, V) == A4
# the order-3 row: the elements of A_4 fixing 4 are the three elements of <(1 2 3)>
assert frozenset(x for x in A4 if x[3] == 3) == c == normaliser(A4, c)
# the order-2 row: A_4 is the disjoint union of V, tV, t^2 V, and tv, t^2 v move <u> for v in V
u0 = cyc(4, [1, 2], [3, 4])
t2 = mul(t, t)
assert t not in V and t2 not in V and mul(inv(t), t2) == t
cosV = [V, ltrans(t, V), ltrans(t2, V)]
assert len(set(cosV)) == 3 and frozenset().union(*cosV) == A4
for v in V:
    assert mul(v, u0, inv(v)) == u0
    assert mul(t, v, u0, inv(mul(t, v))) == cyc(4, [1, 4], [2, 3])
    assert mul(t2, v, u0, inv(mul(t2, v))) == cyc(4, [1, 3], [2, 4])
assert normaliser(A4, u) == V
# the numbers of conjugates divide the index: 3 | 6, 4 | 4, 3 | 3 in S_3
assert (12 // 2) % 3 == 0 and (12 // 3) % 4 == 0 and (6 // 2) % 3 == 0
done("grp.actions.pair-s3-and-a4-on-subgroups")


# --- dihedral groups as permutations of the vertices 0..n-1 --------------------------
def dihedral(n):
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return r, s


def pw(p, k):
    out = ident(len(p))
    for _ in range(k % 10 ** 6):
        out = mul(p, out)
    return out


# --- grp.actions.eg-reflection-subgroups-of-dihedral --------------------------------
for n in range(3, 13):
    r, s = dihedral(n)
    G = closure([r, s], n)
    assert len(G) == 2 * n
    assert mul(s, r, inv(s)) == inv(r)
    refl = [mul(pw(r, i), s) for i in range(n)]
    assert len(set(refl)) == n and all(mul(x, x) == ident(n) for x in refl)
    for i in range(n):
        # r (r^i s) r^{-1} = r^{i+2} s and s (r^i s) s^{-1} = r^{-i} s
        assert mul(r, refl[i], inv(r)) == refl[(i + 2) % n]
        assert mul(s, refl[i], inv(s)) == refl[(-i) % n]
    rsubs = {frozenset([ident(n), x]) for x in refl}
    assert len(rsubs) == n
    orbs = orbits_on_subgroups(G, rsubs)
    Hs = frozenset([ident(n), s])
    N = normaliser(G, Hs)
    if n % 2:
        assert sorted(len(o) for o in orbs) == [n]
        assert N == Hs
    else:
        assert sorted(len(o) for o in orbs) == [n // 2, n // 2]
        even = {frozenset([ident(n), refl[i]]) for i in range(0, n, 2)}
        assert even in orbs
        h = pw(r, n // 2)
        assert N == frozenset([ident(n), h, s, mul(h, s)])
        assert N == centraliser(G, Hs)
    if n == 4:
        r2s = mul(r, r, s)
        assert conjugates(G, Hs) == {Hs, frozenset([ident(4), r2s])}
        assert len(G) // len(Hs) == 4
done("grp.actions.eg-reflection-subgroups-of-dihedral")

# --- grp.actions.eg-two-element-subsets-of-s3 ----------------------------------------
pairs = {frozenset(p) for p in combinations(sorted(S3), 2)}
assert len(pairs) == 15
orbit_sizes, stab_sizes = [], {}
left = set(pairs)
while left:
    P = left.pop()
    orb = {ltrans(g, P) for g in S3}
    left -= orb
    orbit_sizes.append(len(orb))
assert sorted(orbit_sizes) == [3, 3, 3, 6]
for P in pairs:
    K = frozenset(g for g in S3 if ltrans(g, P) == P)
    stab_sizes[P] = len(K)
    a, b = sorted(P)
    ratio = mul(b, inv(a))
    if cycle_type(ratio) == (1, 2):
        assert len(K) == 2 and P == frozenset(mul(x, a) for x in K)
    else:
        assert cycle_type(ratio) == (3,) and len(K) == 1
assert sum(1 for v in stab_sizes.values() if v == 2) == 9
assert sum(1 for v in stab_sizes.values() if v == 1) == 6
P0 = frozenset([e3, cyc(3, [1, 2])])
assert frozenset(g for g in S3 if ltrans(g, P0) == P0) == t12
orb0 = {ltrans(g, P0) for g in S3}
assert orb0 == {P0, frozenset([cyc(3, [1, 3]), cyc(3, [1, 2, 3])]), frozenset([cyc(3, [2, 3]), cyc(3, [1, 3, 2])])}
assert mul(cyc(3, [1, 3]), cyc(3, [1, 2])) == cyc(3, [1, 2, 3])
assert mul(cyc(3, [2, 3]), cyc(3, [1, 2])) == cyc(3, [1, 3, 2])
P1 = frozenset([e3, cyc(3, [1, 2, 3])])
orb1 = {ltrans(g, P1) for g in S3}
assert len(orb1) == 6 and frozenset([e3, cyc(3, [1, 3, 2])]) in orb1
done("grp.actions.eg-two-element-subsets-of-s3")

# --- grp.actions.false-normaliser-is-normal ------------------------------------------
assert normaliser(S3, t12) == t12 and not is_normal(S3, t12)
assert normaliser(S3, t23) == t23 and t23 != t12
done("grp.actions.false-normaliser-is-normal")

# --- grp.actions.false-number-of-conjugates-is-index ----------------------------------
C2 = gen(2, (1, 0))
triv2 = frozenset([ident(2)])
assert len(conjugates(C2, triv2)) == 1 and len(C2) // len(triv2) == 2
r, s = dihedral(4)
D4 = closure([r, s], 4)
Hs = frozenset([e4, s])
assert len(conjugates(D4, Hs)) == 2 and len(D4) // len(Hs) == 4
assert normaliser(D4, Hs) == frozenset([e4, mul(r, r), s, mul(r, r, s)])
done("grp.actions.false-number-of-conjugates-is-index")

# --- grp.actions.false-conjugate-inside-means-normalises ------------------------------
# affine maps x -> a x + b of Q, stored as (a, b); compose(f, g) is f after g
x, n = sympy.symbols("x n")


def affine(a, b):
    return sympy.Lambda(x, a * x + b)


def compose(f, g):
    return sympy.Lambda(x, sympy.expand(f(g(x))))


g = affine(2, 0)
g_inv = affine(sympy.Rational(1, 2), 0)
assert sympy.simplify(compose(g, g_inv)(x) - x) == 0
t_n = affine(1, n)
assert sympy.simplify(compose(compose(g, t_n), g_inv)(x) - (x + 2 * n)) == 0
assert sympy.simplify(compose(compose(g_inv, t_n), g)(x) - (x + n / 2)) == 0
# t_1 is not of the form g t_m g^{-1} with m an integer: that would need 2m = 1
assert sympy.solve(sympy.Eq(2 * n, 1), n) == [sympy.Rational(1, 2)]
done("grp.actions.false-conjugate-inside-means-normalises")

# --- grp.actions.false-isomorphic-subgroups-are-conjugate -----------------------------
W = frozenset([e4, cyc(4, [1, 2]), cyc(4, [3, 4]), cyc(4, [1, 2], [3, 4])])
assert all(mul(a, b) == mul(b, a) for a in W for b in W) and all(mul(a, a) == e4 for a in W)
assert all(mul(a, b) == mul(b, a) for a in V for b in V) and all(mul(a, a) == e4 for a in V)
assert is_normal(S4, V) and len(conjugates(S4, W)) == 3
assert V not in conjugates(S4, W)
# the three conjugates of W, one for each splitting of {1,2,3,4} into two pairs
WS = {frozenset([e4, cyc(4, [a, b]), cyc(4, [c_, d]), cyc(4, [a, b], [c_, d])])
      for a, b, c_, d in [(1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3)]}
assert conjugates(S4, W) == WS and len(WS) == 3
assert len(normaliser(S4, W)) == 8 and 24 // 8 == 3
# D_4: <r^2> normal, <s> not
rD, sD = dihedral(4)
D4_ = closure([rD, sD], 4)
assert is_normal(D4_, frozenset([e4, mul(rD, rD)])) and not is_normal(D4_, frozenset([e4, sD]))
# V as a group on its own: three subgroups of order 2, no two conjugate in V
orders2 = [frozenset([e4, v]) for v in V - {e4}]
assert len(set(orders2)) == 3 and all(conjugates(V, H2) == {H2} for H2 in orders2)
done("grp.actions.false-isomorphic-subgroups-are-conjugate")

# --- grp.actions.false-conjugation-stabiliser-divides-size -----------------------------
for Sub in (frozenset([e3]), frozenset([cyc(3, [1, 2, 3]), cyc(3, [1, 3, 2])]), A3):
    K = frozenset(g for g in S3 if conj(Sub, g) == Sub)
    assert K == S3 and len(Sub) % len(K) != 0
done("grp.actions.false-conjugation-stabiliser-divides-size")

# --- grp.actions.false-stabiliser-of-a-subset-has-its-size ---------------------------
C3 = gen(3, cyc(3, [1, 2, 3]))
g3 = cyc(3, [1, 2, 3])
S2 = frozenset([e3, g3])
assert frozenset(y for y in C3 if ltrans(y, S2) == S2) == frozenset([e3])
assert ltrans(g3, S2) == frozenset([g3, mul(g3, g3)]) != S2
done("grp.actions.false-stabiliser-of-a-subset-has-its-size")

# --- x.grp.actions.subgroups-and-subsets.01 -------------------------------------------
H = gen(4, cyc(4, [1, 2, 3]))
assert len(conjugates(S4, H)) == 4
assert conjugates(S4, H) == {gen(4, cyc(4, [1, 2, 3])), gen(4, cyc(4, [1, 2, 4])),
                             gen(4, cyc(4, [1, 3, 4])), gen(4, cyc(4, [2, 3, 4]))}
assert sum(1 for p in S4 if cycle_type(p) == (1, 3)) == 8
assert normaliser(S4, H) == frozenset(p for p in S4 if p[3] == 3)
assert len(S4) // len(H) == 8
done("x.grp.actions.subgroups-and-subsets.01")

# --- x.grp.actions.subgroups-and-subsets.02 -------------------------------------------
Hc = gen(3, cyc(3, [1, 2]))
for gg in S3:
    coset = ltrans(gg, Hc)
    stab = frozenset(y for y in S3 if ltrans(y, coset) == coset)
    assert stab == conj(Hc, gg)
assert {ltrans(gg, Hc) for gg in S3} == {frozenset(mul(gg, h) for h in Hc) for gg in S3}
assert len({ltrans(gg, Hc) for gg in S3}) == 3
done("x.grp.actions.subgroups-and-subsets.02")

# --- x.grp.actions.subgroups-and-subsets.03 -------------------------------------------
triv3 = frozenset([e3])
assert triv3 <= t12 and not normaliser(S3, triv3) <= normaliser(S3, t12)
assert t12 <= S3 and not normaliser(S3, S3) <= normaliser(S3, t12)
for G in (S3, S4):
    subs = all_subgroups(G)
    for K in subs:
        for H in subs:
            if H <= K:
                assert normaliser(K, H) == normaliser(G, H) & K
done("x.grp.actions.subgroups-and-subsets.03")

# --- x.grp.actions.subgroups-and-subsets.04 -------------------------------------------
S5 = S(5)
fives = [p for p in S5 if cycle_type(p) == (5,)]
assert len(fives) == 24
P5 = gen(5, cyc(5, [1, 2, 3, 4, 5]))
order5 = {gen(5, p) for p in fives}
assert len(order5) == 6 and conjugates(S5, P5) == order5
N5 = normaliser(S5, P5)
assert len(N5) == 20
sig = cyc(5, [2, 3, 5, 4])
assert mul(sig, cyc(5, [1, 2, 3, 4, 5]), inv(sig)) == cyc(5, [1, 3, 5, 2, 4])
assert cyc(5, [1, 3, 5, 2, 4]) == mul(cyc(5, [1, 2, 3, 4, 5]), cyc(5, [1, 2, 3, 4, 5]))
assert gen(5, cyc(5, [1, 2, 3, 4, 5]), sig) == N5
# the stabiliser of the point 1 in N5 has 4 elements, the powers of sig
assert frozenset(p for p in N5 if p[0] == 0) == gen(5, sig)
A5 = A(5)
assert conjugates(A5, P5) == order5
NA = normaliser(A5, P5)
assert NA == N5 & A5 and len(NA) == 10
assert sign(sig) == -1 and mul(sig, sig) == cyc(5, [2, 5], [3, 4])
assert gen(5, cyc(5, [1, 2, 3, 4, 5]), cyc(5, [2, 5], [3, 4])) == NA
done("x.grp.actions.subgroups-and-subsets.04")

# --- x.grp.actions.subgroups-and-subsets.05 -------------------------------------------
r2 = mul(r, r)
assert conj(Hs, r2) == Hs and r2 not in Hs and ltrans(r2, Hs) != Hs
assert len(conjugates(D4, Hs)) == len(D4) // len(normaliser(D4, Hs)) == 2
done("x.grp.actions.subgroups-and-subsets.05")

# --- x.grp.actions.subgroups-and-subsets.06 -------------------------------------------
Kd = frozenset([e4, r2, s, mul(r2, s)])
assert is_normal(D4, Kd) and is_normal(Kd, Hs) and not is_normal(D4, Hs)
assert mul(r, s, inv(r)) == mul(r2, s)
assert all(mul(a, b) == mul(b, a) for a in Kd for b in Kd)
Hs2 = frozenset([e4, mul(r2, s)])
assert Hs2 in conjugates(D4, Hs) and conjugates(Kd, Hs) == {Hs}
# part (c), on every chain H <= K <= G in S_4 and D_4
for G in (S4, D4):
    subs = all_subgroups(G)
    for K in subs:
        if not is_normal(G, K):
            continue
        for H in subs:
            if H <= K and sum(1 for L in subs if L <= K and len(L) == len(H)) == 1:
                assert is_normal(G, H)
done("x.grp.actions.subgroups-and-subsets.06")

# --- x.grp.actions.subgroups-and-subsets.07 -------------------------------------------
# the check against A_5: a subgroup of order 5 has 6 conjugates (asserted above), and 60 divides 6!
assert len(conjugates(A5, P5)) == 6 and factorial(6) % len(A5) == 0 and len(A5) == 60
done("x.grp.actions.subgroups-and-subsets.07")

# --- x.grp.actions.subgroups-and-subsets.10 -------------------------------------------
for p in (2, 3, 5, 7, 11, 13):
    for k in range(1, p):
        assert comb(p, k) % p == 0
for m in range(2, 40):
    for k in range(1, m):
        if gcd(m, k) == 1:
            assert comb(m, k) % m == 0
assert comb(4, 2) == 6 and 6 % 4 != 0
assert comb(4, 3) == 4 and comb(9, 2) == 36 and comb(8, 3) == 56
# the orbits of C_5 on its 2-subsets all have size 5, and of C_4 on its 2-subsets not all
for m, k in ((5, 2), (4, 2)):
    rot = tuple((i + 1) % m for i in range(m))
    Cm = closure([rot], m)
    sizes = []
    left = {frozenset(c) for c in combinations(sorted(Cm), k)}
    while left:
        P = left.pop()
        orb = {ltrans(g, P) for g in Cm}
        left -= orb
        sizes.append(len(orb))
    assert (set(sizes) == {m}) == (gcd(m, k) == 1)
# part (c): in Z/4, {0, 2} has stabiliser {0, 2} and orbit {{0, 2}, {1, 3}}
P02 = frozenset([0, 2])
assert frozenset(a for a in range(4) if frozenset((a + x) % 4 for x in P02) == P02) == P02
assert {frozenset((a + x) % 4 for x in P02) for a in range(4)} == {P02, frozenset([1, 3])}
done("x.grp.actions.subgroups-and-subsets.10")

# --- x.grp.actions.subgroups-and-subsets.11 -------------------------------------------
# Q_8 as 2 x 2 complex matrices
I2 = sympy.eye(2)
qi = sympy.Matrix([[sympy.I, 0], [0, -sympy.I]])
qj = sympy.Matrix([[0, 1], [-1, 0]])
qk = qi * qj
Q8 = {}
frontier = [I2]
while frontier:
    m = frontier.pop()
    key = tuple(m)
    if key in Q8:
        continue
    Q8[key] = m
    frontier += [m * qi, m * qj]
assert len(Q8) == 8
Q8m = list(Q8.values())


def qkey(m):
    return tuple(sympy.expand(z) for z in m)


def qsub(gens):
    out = {qkey(I2): I2}
    frontier = [I2]
    while frontier:
        m = frontier.pop()
        for gq in gens:
            y = sympy.expand(gq * m)
            if qkey(y) not in out:
                out[qkey(y)] = y
                frontier.append(y)
    return out


q_subs = {frozenset(qsub([m]).keys()) for m in Q8m}
q_subs |= {frozenset(qsub([a, b]).keys()) for a in Q8m for b in Q8m}
assert sorted(len(Hq) for Hq in q_subs) == [1, 2, 4, 4, 4, 8]
for Hq in q_subs:
    for gq in Q8m:
        ginv = gq.inv()
        assert frozenset(qkey(gq * Q8[h] * ginv) for h in Hq) == Hq
assert qi * qj != qj * qi
done("x.grp.actions.subgroups-and-subsets.11")

# --- x.grp.actions.subgroups-and-subsets.12 -------------------------------------------
assert normaliser(S4, V) == S4 and centraliser(S4, V) == V
Dw = frozenset([e4, cyc(4, [1, 2]), cyc(4, [3, 4]), cyc(4, [1, 2], [3, 4]), cyc(4, [1, 3], [2, 4]),
                cyc(4, [1, 4], [2, 3]), cyc(4, [1, 3, 2, 4]), cyc(4, [1, 4, 2, 3])])
assert normaliser(S4, W) == Dw and centraliser(S4, W) == W
# the automorphisms of V induced by S_4: all 6 permutations of the three involutions
inv3 = sorted(V - {e4})
induced = {tuple(inv3.index(mul(gg, v, inv(gg))) for v in inv3) for gg in S4}
assert len(induced) == 6
# on W: the swap of (1 2) and (3 4), fixing (1 2)(3 4), and the identity
invw = [cyc(4, [1, 2]), cyc(4, [3, 4]), cyc(4, [1, 2], [3, 4])]
inducedw = {tuple(invw.index(mul(gg, v, inv(gg))) for v in invw) for gg in Dw}
assert inducedw == {(0, 1, 2), (1, 0, 2)}
# Aut(V_4) has order 6: every bijection of the three involutions fixing e is an automorphism
def preserves(p, A_, B_):
    img = lambda X: frozenset(p[i - 1] + 1 for i in X)
    return {img(A_), img(B_)} == {frozenset(A_), frozenset(B_)}


assert centraliser(S4, [cyc(4, [1, 2], [3, 4])]) == frozenset(p for p in S4 if preserves(p, [1, 2], [3, 4])) == Dw
assert centraliser(S4, [cyc(4, [1, 3], [2, 4])]) == frozenset(p for p in S4 if preserves(p, [1, 3], [2, 4]))
assert frozenset(p for p in Dw if preserves(p, [1, 3], [2, 4])) == V
img13 = lambda p: frozenset(p[i - 1] + 1 for i in (1, 3))
assert [img13(cyc(4, *cs)) for cs in ([[1, 2]], [[3, 4]], [[1, 3, 2, 4]], [[1, 4, 2, 3]])] == \
    [frozenset([2, 3]), frozenset([1, 4]), frozenset([3, 2]), frozenset([4, 1])]
done("x.grp.actions.subgroups-and-subsets.12")

# --- x.grp.actions.subgroups-and-subsets.13 -------------------------------------------
r4, s13 = cyc(4, [1, 2, 3, 4]), cyc(4, [1, 3])
D = gen(4, r4, s13)
assert D == frozenset([e4, r4, cyc(4, [1, 3], [2, 4]), cyc(4, [1, 4, 3, 2]), s13, cyc(4, [2, 4]),
                       cyc(4, [1, 2], [3, 4]), cyc(4, [1, 4], [2, 3])])
assert mul(r4, s13) == cyc(4, [1, 4], [2, 3]) and mul(r4, r4, r4, s13) == cyc(4, [1, 2], [3, 4])
assert mul(r4, r4, s13) == cyc(4, [2, 4])
subsS4 = all_subgroups(S4)
answer = {H for H in subsS4 if normaliser(S4, H) == D}
assert answer == {gen(4, cyc(4, [1, 3], [2, 4])), gen(4, r4),
                  frozenset([e4, s13, cyc(4, [2, 4]), cyc(4, [1, 3], [2, 4])]), D}
normal_in_D = {H for H in all_subgroups(D) if is_normal(D, H)}
assert len(normal_in_D) == 6
assert normal_in_D - answer == {frozenset([e4]), V}
assert not is_normal(S4, D) and normaliser(S4, D) == D
# every subgroup of D, by order, as the solution derives them
rr = lambda i: pw(r4, i % 4)
refl4 = [mul(rr(i), s13) for i in range(4)]
for i in range(4):
    for j in range(4):
        assert mul(refl4[i], refl4[j]) == rr(i - j)
subsD = all_subgroups(D)
assert sorted(len(H) for H in subsD) == [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]
assert {H for H in subsD if len(H) == 2 and is_normal(D, H)} == {frozenset([e4, rr(2)])}
assert all(len(conjugates(D, frozenset([e4, x]))) == 2 for x in refl4)
assert {H for H in subsD if len(H) == 4} == {gen(4, r4), frozenset([e4, rr(2), refl4[0], refl4[2]]),
                                              frozenset([e4, rr(2), refl4[1], refl4[3]])}
assert frozenset([e4, rr(2), refl4[1], refl4[3]]) == V
assert len(conjugates(S4, D)) == 3
assert mul(cyc(4, [1, 2]), r4, inv(cyc(4, [1, 2]))) == cyc(4, [1, 3, 4, 2]) and cyc(4, [1, 3, 4, 2]) not in D
done("x.grp.actions.subgroups-and-subsets.13")

# --- x.grp.actions.subgroups-and-subsets.14 -------------------------------------------
m_ = sympy.symbols("m", integer=True)
gm = sympy.diag(2, 1)
hm = sympy.Matrix([[1, m_], [0, 1]])
assert sympy.simplify(gm * hm * gm.inv() - sympy.Matrix([[1, 2 * m_], [0, 1]])) == sympy.zeros(2)
assert sympy.simplify(gm.inv() * hm * gm - sympy.Matrix([[1, m_ / 2], [0, 1]])) == sympy.zeros(2)
# g has infinite order: g^k = diag(2^k, 1), which is not I for k >= 1
assert all(gm ** j == sympy.diag(2 ** j, 1) != sympy.eye(2) for j in range(1, 20))
# the cosets aH, a = diag(q, 1): a^{-1} a' = diag(q'/q, 1), which lies in H (rows (1, m), (0, 1)) only when q' = q
q1, q2 = sympy.symbols("q1 q2", positive=True)
assert sympy.simplify(sympy.diag(q1, 1).inv() * sympy.diag(q2, 1) - sympy.diag(q2 / q1, 1)) == sympy.zeros(2)
assert sympy.solve(sympy.Eq(q2 / q1, 1), q2) == [q1]
done("x.grp.actions.subgroups-and-subsets.14")

# --- x.grp.actions.subgroups-and-subsets.15 -------------------------------------------
assert len(subsS4) == 30
counts = {}
for H in subsS4:
    counts[len(H)] = counts.get(len(H), 0) + 1
assert counts == {1: 1, 2: 9, 3: 4, 4: 7, 6: 4, 8: 3, 12: 1, 24: 1}
orbs = orbits_on_subgroups(S4, subsS4)
assert len(orbs) == 11
table = sorted((len(next(iter(o))), len(o), len(normaliser(S4, next(iter(o))))) for o in orbs)
assert table == sorted([(1, 1, 24), (2, 6, 4), (2, 3, 8), (3, 4, 6), (4, 3, 8), (4, 1, 24), (4, 3, 8),
                        (6, 4, 6), (8, 3, 8), (12, 1, 24), (24, 1, 24)])
reps = {
    "<(1 2)>": (gen(4, cyc(4, [1, 2])), 6, frozenset([e4, cyc(4, [1, 2]), cyc(4, [3, 4]), cyc(4, [1, 2], [3, 4])])),
    "<(1 2)(3 4)>": (gen(4, cyc(4, [1, 2], [3, 4])), 3, Dw),
    "<(1 2 3)>": (gen(4, cyc(4, [1, 2, 3])), 4, frozenset(p for p in S4 if p[3] == 3)),
    "<(1 2 3 4)>": (gen(4, r4), 3, D),
    "W": (W, 3, Dw),
    "Sym{1,2,3}": (frozenset(p for p in S4 if p[3] == 3), 4, frozenset(p for p in S4 if p[3] == 3)),
    "D": (D, 3, D),
}
for name, (H, k, N) in reps.items():
    assert len(conjugates(S4, H)) == k and normaliser(S4, H) == N, name
for H in (frozenset([e4]), V, A4, S4):
    assert is_normal(S4, H)
# the subgroups of order 6 are the stabilisers of the four points
assert {H for H in subsS4 if len(H) == 6} == {frozenset(p for p in S4 if p[i] == i) for i in range(4)}
# a subgroup of order 4 containing a transposition (a b) is {e, (a b), (c d), (a b)(c d)}
for H in subsS4:
    if len(H) == 4 and any(cycle_type(p) == (1, 1, 2) for p in H):
        tr = [p for p in H if cycle_type(p) == (1, 1, 2)]
        assert len(tr) == 2 and mul(tr[0], tr[1]) in H and cycle_type(mul(tr[0], tr[1])) == (2, 2)
done("x.grp.actions.subgroups-and-subsets.15")


# --- x.grp.actions.subgroups-and-subsets.16 -------------------------------------------
def phi(m):
    return sum(1 for a in range(1, m + 1) if gcd(a, m) == 1)


observed = {}
for m in range(3, 8):
    Sm = S(m)
    cm = tuple((i + 1) % m for i in range(m))          # the cycle (0 1 ... m-1) on points 0..m-1
    Cm = closure([cm], m)
    Nm = normaliser(Sm, Cm)
    observed[m] = len(Nm)
    assert len(Nm) == m * phi(m)
    affine_maps = frozenset(tuple((a * i + b) % m for i in range(m))
                            for a in range(1, m) if gcd(a, m) == 1 for b in range(m))
    assert Nm == affine_maps
    ncycles = sum(1 for p in Sm if cycle_type(p) == (m,))
    assert ncycles == factorial(m - 1)
    assert len(conjugates(Sm, Cm)) == factorial(m - 1) // phi(m)
    # each subgroup generated by an m-cycle holds phi(m) m-cycles, and these sets partition the m-cycles
    mcyc = [p for p in Sm if cycle_type(p) == (m,)]
    groups_of = {closure([p], m) for p in mcyc}
    blocks = [frozenset(p for p in Hc_ if cycle_type(p) == (m,)) for Hc_ in groups_of]
    assert all(len(b) == phi(m) for b in blocks) and sum(len(b) for b in blocks) == len(mcyc)
    assert frozenset().union(*blocks) == frozenset(mcyc)
    # sigma normalises <c> exactly when sigma c sigma^{-1} lies in <c>
    assert Nm == frozenset(sg for sg in Sm if mul(sg, cm, inv(sg)) in Cm)
    # the centraliser of c is <c>
    assert centraliser(Sm, [cm]) == Cm
    if m == 4:
        # on points 0..3, c = (0 1 2 3) is the lesson's (1 2 3 4); the normaliser is the dihedral group D of Exercise 13
        assert Nm == D
assert observed == {3: 6, 4: 8, 5: 20, 6: 12, 7: 42}
# for m = 4 the normaliser is a dihedral group of order 8; for m = 3 it is all of S_3
assert observed[3] == 6 == len(S3)
done("x.grp.actions.subgroups-and-subsets.16")
