"""Checks of the concrete claims in 01-actions.md.

Run from the cluster directory: python3 checks/actions.py
Needs sympy (pip install sympy). Points are numbered from 0 here, from 1 in the lesson.
Permutations are tuples p with p[i] the image of i; compose(a, b) is the lesson's product ab (apply b first).
"""
from itertools import combinations, permutations, product
from math import factorial, gcd

import sympy
from sympy.combinatorics import Permutation


def compose(*ps):
    """The lesson's product p1 p2 ... pk: apply pk first and p1 last."""
    n = len(ps[0])
    out = tuple(range(n))
    for p in reversed(ps):
        out = tuple(p[out[i]] for i in range(n))
    return out


def ident(n):
    return tuple(range(n))


def inverse(p):
    q = [0] * len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles (0-based)."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def generate(gens):
    n = len(gens[0])
    seen = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        g = frontier.pop()
        for s in gens:
            h = compose(s, g)
            if h not in seen:
                seen.add(h)
                frontier.append(h)
    return seen


def order(p):
    k, q = 1, p
    while q != ident(len(p)):
        q = compose(p, q)
        k += 1
    return k


def done(unit):
    print("ok", unit)


S3 = set(permutations(range(3)))
S4 = set(permutations(range(4)))
S5 = set(permutations(range(5)))

# --- grp.actions.pair-diagonals-and-turning-the-plane ------------------------------
r, s = cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))
e4 = ident(4)
D4 = generate([r, s])
assert len(D4) == 8
names = {"e": e4, "r": r, "r2": compose(r, r), "r3": compose(r, r, r), "s": s, "rs": compose(r, s),
         "r2s": compose(r, r, s), "r3s": compose(r, r, r, s)}
assert set(names.values()) == D4
assert names["rs"] == cyc(4, (0, 1), (2, 3)) and names["r2s"] == cyc(4, (0, 2))
assert names["r3s"] == cyc(4, (0, 3), (1, 2)) and names["r2"] == cyc(4, (0, 2), (1, 3))
diagonals = [frozenset({0, 2}), frozenset({1, 3})]


def on_set(g, A):
    return frozenset(g[a] for a in A)


keeps = {k for k, g in names.items() if all(on_set(g, d) == d for d in diagonals)}
swaps = {k for k, g in names.items() if on_set(g, diagonals[0]) == diagonals[1]}
assert keeps == {"e", "r2", "s", "r2s"} and swaps == {"r", "r3", "rs", "r3s"}
# the induced map to the two permutations of the diagonals is a homomorphism
sigma = {g: (0 if on_set(g, diagonals[0]) == diagonals[0] else 1) for g in D4}
assert all(sigma[compose(g, h)] == (sigma[g] + sigma[h]) % 2 for g in D4 for h in D4)
# case 2: turning through t then through u is turning through t + u; turning through 2 pi k does nothing
t, u = sympy.symbols("t u", real=True)


def turn(a):
    return sympy.Matrix([[sympy.cos(a), -sympy.sin(a)], [sympy.sin(a), sympy.cos(a)]])


assert sympy.simplify(turn(t) * turn(u) - turn(t + u)) == sympy.zeros(2, 2)
assert all(turn(2 * sympy.pi * k) == sympy.eye(2) for k in range(-3, 4))
assert all(turn(a) != sympy.eye(2) for a in (sympy.pi, sympy.pi / 2, 1, sympy.Rational(1, 3)))
done("grp.actions.pair-diagonals-and-turning-the-plane")

# --- grp.actions.eg-dihedral-on-vertices -------------------------------------------
for n in range(3, 10):
    rot = cyc(n, tuple(range(n)))
    ref = tuple((-i) % n for i in range(n))          # reflection in the line through vertex 0
    Dn = generate([rot, ref])
    assert len(Dn) == 2 * n and factorial(n) % (2 * n) == 0   # faithful: 2n distinct permutations
    rotations = generate([rot])
    reflections = Dn - rotations
    assert len(reflections) == n
    assert all(not any(g[i] == i for i in range(n)) for g in rotations if g != ident(n))
    fixed_counts = sorted(sum(g[i] == i for i in range(n)) for g in reflections)
    if n % 2:
        assert fixed_counts == [1] * n
    else:
        assert fixed_counts == [0] * (n // 2) + [2] * (n // 2)
    assert not any(all(g[i] == i for g in Dn) for i in range(n))   # no point fixed by the whole group
    if n == 3:
        assert Dn == S3
    else:
        assert 2 * n < factorial(n)
done("grp.actions.eg-dihedral-on-vertices")

# --- grp.actions.eg-permuting-variables --------------------------------------------
x = sympy.symbols("x1:5")


def act_poly(p, f):
    """sigma . f: replace each x_i by x_{sigma(i)}."""
    return sympy.expand(f.subs({x[i]: x[p[i]] for i in range(len(p))}, simultaneous=True))


assert act_poly(cyc(4, (0, 1, 2)), x[0] ** 2 * x[1]) == x[1] ** 2 * x[2]
generic = x[0] ** 3 * x[1] ** 2 * x[2] + 5 * x[1] * x[3] ** 4 + 7 * x[0] * x[2] ** 2 + x[3]
for g in S4:
    for h in S4:
        assert act_poly(g, act_poly(h, generic)) == act_poly(compose(g, h), generic)
assert act_poly(e4, generic) == generic
# the inverse-free rule with sigma^{-1} gives a right action instead: it fails the left law somewhere
bad = lambda p, f: act_poly(inverse(p), f)
assert any(bad(g, bad(h, generic)) != bad(compose(g, h), generic) for g in S4 for h in S4)
done("grp.actions.eg-permuting-variables")

# --- grp.actions.false-right-multiplication-is-a-left-action -----------------------
g, h, xx = cyc(3, (0, 1)), cyc(3, (0, 2)), ident(3)
gh, hg = compose(g, h), compose(h, g)
assert gh == cyc(3, (0, 2, 1)) and hg == cyc(3, (0, 1, 2)) and gh != hg
right = lambda a, y: compose(y, a)          # a . y = y a
assert right(gh, xx) != right(g, right(h, xx))
assert all(right(compose(a, b), y) == right(b, right(a, y)) for a in S3 for b in S3 for y in S3)  # a right action
fixed = lambda a, y: compose(y, inverse(a))  # a . y = y a^{-1}
assert all(fixed(compose(a, b), y) == fixed(a, fixed(b, y)) for a in S3 for b in S3 for y in S3)
# on an abelian group the rule is a left action
C4 = generate([cyc(4, (0, 1, 2, 3))])
assert all(right(compose(a, b), y) == right(a, right(b, y)) for a in C4 for b in C4 for y in C4)
done("grp.actions.false-right-multiplication-is-a-left-action")

# --- grp.actions.false-faithful-moves-every-point -----------------------------------
t3 = cyc(3, (0, 1))
assert t3 != ident(3) and t3[2] == 2
done("grp.actions.false-faithful-moves-every-point")

# --- grp.actions.false-kernel-is-some-stabiliser ------------------------------------
V = generate([cyc(4, (0, 1)), cyc(4, (2, 3))])
assert len(V) == 4
stabs = [frozenset(g for g in V if g[i] == i) for i in range(4)]
assert stabs[0] == stabs[1] == frozenset({e4, cyc(4, (2, 3))})
assert stabs[2] == stabs[3] == frozenset({e4, cyc(4, (0, 1))})
kernel = frozenset.intersection(*stabs)
assert kernel == frozenset({e4}) and kernel not in stabs


def kernel_is_a_stabiliser(images, k):
    """images: the list of permutations (of 0..k-1) by which the elements of a group act."""
    stab = [frozenset(j for j, p in enumerate(images) if p[i] == i) for i in range(k)]
    ker = frozenset.intersection(*stab)
    return ker in stab


# a larger group with fewer points: S_3 on three points; its stabilisers are its three subgroups of order 2
S3stabs = [frozenset(g for g in S3 if g[i] == i) for i in range(3)]
assert len(set(S3stabs)) == 3 and all(len(st) == 2 for st in S3stabs)
assert not any(a < b for a in S3stabs for b in S3stabs)
assert frozenset.intersection(*S3stabs) == frozenset({ident(3)}) and not kernel_is_a_stabiliser(sorted(S3), 3)
# C_4 has exactly one subgroup of order 2
C4p = generate([cyc(4, (0, 1, 2, 3))])
assert len([q for q in C4p if order(q) == 2]) == 1
# the witness V is not cyclic: every element other than e has order 2, and it is abelian
assert all(order(g) == 2 for g in V if g != e4)
assert all(compose(g, h) == compose(h, g) for g in V for h in V)
# every action of C_2, C_3 and C_4 on 1..5 points, and of V_4 on 1..3 points, has its kernel among the stabilisers
for m in (2, 3, 4):
    for k in range(1, 6):
        for p in permutations(range(k)):
            if m % order(p) == 0:
                powers = [ident(k)]
                for _ in range(m - 1):
                    powers.append(compose(p, powers[-1]))
                assert kernel_is_a_stabiliser(powers, k)
for k in range(1, 4):
    Sk = list(permutations(range(k)))
    invols = [p for p in Sk if compose(p, p) == ident(k)]
    for a in invols:
        for b in invols:
            if compose(a, b) == compose(b, a):
                images = [ident(k), a, b, compose(a, b)]   # V_4 = {e, a, b, ab}
                assert kernel_is_a_stabiliser(images, k)
done("grp.actions.false-kernel-is-some-stabiliser")

# --- grp.actions.false-fix-of-product -----------------------------------------------
sw = cyc(2, (0, 1))
Fix = lambda p: {i for i in range(len(p)) if p[i] == i}
assert Fix(compose(sw, sw)) == {0, 1} and Fix(sw) & Fix(sw) == set()
for k in range(1, 5):
    Sk = list(permutations(range(k)))
    assert all(Fix(a) & Fix(b) <= Fix(compose(a, b)) for a in Sk for b in Sk)
done("grp.actions.false-fix-of-product")

# --- grp.actions.false-monoid-acts-by-permutations ----------------------------------
idm, cp = (0, 1), (0, 0)                     # the identity map and the constant map with value p = 0
M = {idm, cp}
assert all(compose(a, b) in M for a in M for b in M) and compose(cp, cp) == cp
assert all(compose(a, b)[y] == a[b[y]] for a in M for b in M for y in (0, 1))   # law (A2) for evaluation
assert all(idm[y] == y for y in (0, 1))                                          # law (A1)
assert len(set(cp)) == 1                                                          # c is not a bijection
assert not any(compose(m, cp) == idm or compose(cp, m) == idm for m in M)         # c has no inverse in M
done("grp.actions.false-monoid-acts-by-permutations")

# --- x.grp.actions.actions.01 (instances only) ---------------------------------------
# actions of C_4 on three points <-> permutations p of 0,1,2 with p^4 = e
assert len([p for p in S3 if 4 % order(p) == 0]) == 4
done("x.grp.actions.actions.01 (instances only)")

# --- x.grp.actions.actions.02 -------------------------------------------------------
by_order = {}
for p in S5:
    by_order[order(p)] = by_order.get(order(p), 0) + 1
assert by_order == {1: 1, 2: 25, 3: 20, 4: 30, 5: 24, 6: 20}
assert sum(c for o, c in by_order.items() if 6 % o == 0) == 66
assert by_order[6] == 20
# 25 elements of order 2: 10 transpositions and 15 products of two disjoint transpositions
cycle_type = lambda p: tuple(sorted(len(c) for c in Permutation(list(p)).cyclic_form))
assert len([p for p in S5 if cycle_type(p) == (2,)]) == 10 and len([p for p in S5 if cycle_type(p) == (2, 2)]) == 15
assert len([p for p in S5 if cycle_type(p) == (2, 3)]) == 20 and len([p for p in S5 if cycle_type(p) == (3,)]) == 20
done("x.grp.actions.actions.02")

# --- x.grp.actions.actions.04 -------------------------------------------------------
const = lambda gg, y: 0                      # every element sends every point to the first point
X2 = [0, 1]
G2 = [0, 1]                                  # C_2 written additively
assert all(const((a + b) % 2, y) == const(a, const(b, y)) for a in G2 for b in G2 for y in X2)
assert const(0, 1) != 1
done("x.grp.actions.actions.04")

# --- x.grp.actions.actions.05 -------------------------------------------------------
assert factorial(5) % 7 != 0
assert 8 not in {order(p) for p in S4}
assert sorted({order(p) for p in S4}) == [1, 2, 3, 4]
done("x.grp.actions.actions.05")

# --- x.grp.actions.actions.06 -------------------------------------------------------
f6 = x[0] * x[2] + x[1] * x[3]
a6, b6 = cyc(4, (0, 1, 2, 3)), cyc(4, (0, 2))
assert act_poly(a6, f6) == f6 and act_poly(b6, f6) == f6
assert act_poly(cyc(4, (0, 1)), f6) == sympy.expand(x[1] * x[2] + x[0] * x[3]) != f6
H6 = generate([a6, b6])
assert H6 == D4                     # the two permutations generate the eight symmetries of the square
stab6 = {p for p in S4 if act_poly(p, f6) == f6}
assert stab6 == H6 and len(stab6) == 8
orbit6 = {act_poly(p, f6) for p in S4}
assert orbit6 == {sympy.expand(x[0] * x[1] + x[2] * x[3]), f6, sympy.expand(x[0] * x[3] + x[1] * x[2])}
# the sum of the images of x1 x3 over the eight elements is four times f6
assert sympy.expand(sum(act_poly(p, x[0] * x[2]) for p in H6) - 4 * f6) == 0
# every subgroup of S_4 containing H6 is H6 or S_4, so every valid polynomial has stabiliser H6
assert all(len(generate(list(H6) + [p])) == 24 for p in S4 - H6)
done("x.grp.actions.actions.06")

# --- x.grp.actions.actions.07 -------------------------------------------------------
f7 = x[0] + x[1] - x[2] - x[3]
stab7 = {p for p in S4 if act_poly(p, f7) == f7}
assert stab7 == {e4, cyc(4, (0, 1)), cyc(4, (2, 3)), cyc(4, (0, 1), (2, 3))}
assert act_poly(cyc(4, (0, 2), (1, 3)), f7) == -f7
done("x.grp.actions.actions.07")

# --- x.grp.actions.actions.08 -------------------------------------------------------
S7 = list(permutations(range(7)))
orders_in = {k: {order(p) for p in permutations(range(k))} for k in range(0, 7)}
assert all(orders_in[k] <= {1, 2, 3, 4} for k in range(0, 5)) and 6 in orders_in[5]
assert order(cyc(5, (0, 1, 2), (3, 4))) == 6
assert all(factorial(k) % 4 != 0 and factorial(k) % 8 != 0 for k in range(0, 4))
assert len(generate([cyc(4, (0, 1)), cyc(4, (2, 3))])) == 4      # V_4 on four points
# Q_8 has no faithful action on seven points: no a, b in S_7 with a of order 4, a^2 = b^2, b a b^-1 = a^-1, b not in <a>
order4 = [p for p in S7 if order(p) == 4]
assert len(order4) == 840
found = False
for a in order4:
    a2, ainv = compose(a, a), inverse(a)
    cyclic = {ident(7), a, a2, ainv}
    for b in order4:
        if compose(b, b) == a2 and b not in cyclic and compose(b, a, inverse(b)) == ainv:
            found = True
            break
    if found:
        break
assert not found
# and Q_8 does act faithfully on eight points: build Q_8 as a group of permutations of itself
quat = ["1", "-1", "i", "-i", "j", "-j", "k", "-k"]
table = {("i", "j"): "k", ("j", "k"): "i", ("k", "i"): "j", ("j", "i"): "-k", ("k", "j"): "-i", ("i", "k"): "-j",
         ("i", "i"): "-1", ("j", "j"): "-1", ("k", "k"): "-1"}


def qmul(a, b):
    sa, ua = (-1, a[1:]) if a.startswith("-") else (1, a)
    sb, ub = (-1, b[1:]) if b.startswith("-") else (1, b)
    sign = sa * sb
    if ua == "1":
        u = ub
    elif ub == "1":
        u = ua
    else:
        u = table[(ua, ub)]
    if u.startswith("-"):
        sign, u = -sign, u[1:]
    return u if sign == 1 else ("-" + u)


left = {a: tuple(quat.index(qmul(a, b)) for b in quat) for a in quat}
assert len(set(left.values())) == 8                     # left translation is faithful
for a in quat:
    for b in quat:
        assert left[qmul(a, b)] == compose(left[a], left[b])
# every non-trivial subgroup of Q_8 contains -1: every element other than 1 has a power equal to -1
for a in quat:
    if a != "1":
        assert "-1" in {a, qmul(a, a)}
done("x.grp.actions.actions.08")

# --- x.grp.actions.actions.09 -------------------------------------------------------
pairings = [frozenset({frozenset({0, 1}), frozenset({2, 3})}), frozenset({frozenset({0, 2}), frozenset({1, 3})}),
            frozenset({frozenset({0, 3}), frozenset({1, 2})})]
on_pairing = lambda p, P: frozenset(on_set(p, b) for b in P)
images = {}
for p in S4:
    images[p] = tuple(pairings.index(on_pairing(p, P)) for P in pairings)
assert all(images[compose(a, b)] == compose(images[a], images[b]) for a in S4 for b in S4)
ker9 = {p for p in S4 if images[p] == ident(3)}
assert ker9 == {e4, cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3)), cyc(4, (0, 3), (1, 2))}
assert set(images.values()) == S3
assert images[cyc(4, (0, 1))] == cyc(3, (1, 2))
assert order(images[cyc(4, (0, 1, 2))]) == 3
done("x.grp.actions.actions.09")

# --- x.grp.actions.actions.10 -------------------------------------------------------
g10, h10 = cyc(3, (0, 1)), cyc(3, (0, 2))
f10 = lambda y: 1 if y == 0 else 0
act_bad = lambda g_, f_: (lambda y: f_(g_[y]))           # (g.f)(x) = f(g.x)
lhs = act_bad(g10, act_bad(h10, f10))
rhs = act_bad(compose(g10, h10), f10)
assert lhs(2) == 1 and rhs(2) == 0
assert compose(h10, g10) == cyc(3, (0, 1, 2)) and compose(g10, h10) == cyc(3, (0, 2, 1))
# with the inverse it is a left action, for every function from three points to {0, 1}
act_good = lambda g_, f_: (lambda y: f_(inverse(g_)[y]))
for vals in product((0, 1), repeat=3):
    F = lambda y, vals=vals: vals[y]
    for a in S3:
        for b in S3:
            assert [act_good(a, act_good(b, F))(y) for y in range(3)] == [act_good(compose(a, b), F)(y) for y in range(3)]
done("x.grp.actions.actions.10")

# --- x.grp.actions.actions.13 (instances only) ---------------------------------------
for k in range(1, 4):
    subsets = [frozenset(c) for c in combinations(range(4), k)]
    assert {p for p in S4 if all(on_set(p, A) == A for A in subsets)} == {e4}
done("x.grp.actions.actions.13 (instances only)")

# --- x.grp.actions.actions.14 -------------------------------------------------------
def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, largest), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def lcm_all(parts):
    out = 1
    for p in parts:
        out = out * p // gcd(out, p)
    return out


def least_degree(n):
    k = 1
    while True:
        if any(lcm_all(parts) == n for parts in partitions(k)):
            return k
        k += 1


def formula(n):
    return sum(p ** e for p, e in sympy.factorint(n).items())


table14 = {n: least_degree(n) for n in range(2, 41)}
assert all(table14[n] == formula(n) for n in table14)
assert [table14[n] for n in range(2, 13)] == [2, 3, 4, 5, 5, 7, 8, 9, 7, 11, 7]
done("x.grp.actions.actions.14")

# --- x.grp.actions.actions.15 -------------------------------------------------------
g15, h15 = cyc(3, (0, 1)), cyc(3, (0, 2))
c15 = compose(h15, g15, inverse(h15))
assert c15 == cyc(3, (1, 2))
assert Fix(g15) == {2} and Fix(c15) == {0} and {h15[y] for y in Fix(g15)} == Fix(c15)
for k in range(1, 5):
    Sk = list(permutations(range(k)))
    for a in Sk:
        assert Fix(inverse(a)) == Fix(a)
        assert Fix(a) <= Fix(compose(a, a))
        for b in Sk:
            assert Fix(compose(b, a, inverse(b))) == {b[y] for y in Fix(a)}
assert Fix(compose(sw, sw)) != Fix(sw)
done("x.grp.actions.actions.15")
