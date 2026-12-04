"""Checks of the concrete claims in 02-orbit-stabiliser.md.

Run from the cluster directory: python3 checks/orbit_stabiliser.py
Needs sympy (pip install sympy). Points are numbered from 0 here, from 1 in the lesson.
"""
from itertools import combinations, permutations, product
from math import lcm

from sympy.combinatorics import Permutation, PermutationGroup


def perm(cycles, n):
    return Permutation(cycles, size=n)


def elements(group):
    return list(group.generate())


def orbit_and_stabiliser(elts, point, act):
    """Orbit of `point` and the list of elements fixing it, for the action `act(g, x)`."""
    orbit = {act(g, point) for g in elts}
    stab = [g for g in elts if act(g, point) == point]
    return orbit, stab


def on_points(g, x):
    return g(x)


def on_sets(g, s):
    return frozenset(g(i) for i in s)


def on_tuples(g, t):
    return tuple(g(i) for i in t)


def done(unit):
    print("ok", unit)


# --- grp.actions.pair-square-vertices-and-two-subsets ------------------------------
r, s = perm([[0, 1, 2, 3]], 4), perm([[1, 3]], 4)
D4 = elements(PermutationGroup([r, s]))
assert len(D4) == 8
stab0 = [g for g in D4 if g(0) == 0]
assert sorted(g.array_form for g in stab0) == sorted([[0, 1, 2, 3], s.array_form])
for target in range(4):
    assert len([g for g in D4 if g(0) == target]) == 2
# the eight permutations listed in the lesson (1-based cycles written 0-based)
listed = [perm([], 4), perm([[0, 1, 2, 3]], 4), perm([[0, 2], [1, 3]], 4), perm([[0, 3, 2, 1]], 4),
          perm([[1, 3]], 4), perm([[0, 1], [2, 3]], 4), perm([[0, 2]], 4), perm([[0, 3], [1, 2]], 4)]
assert sorted(g.array_form for g in listed) == sorted(g.array_form for g in D4)
# the table: 1 -> 2 by r and rs; 1 -> 3 by r^2 and r^2 s; 1 -> 4 by r^3 and r^3 s
assert {tuple(g.array_form) for g in D4 if g(0) == 1} == {tuple(perm([[0, 1, 2, 3]], 4).array_form),
                                                          tuple(perm([[0, 1], [2, 3]], 4).array_form)}
assert {tuple(g.array_form) for g in D4 if g(0) == 2} == {tuple(perm([[0, 2], [1, 3]], 4).array_form),
                                                          tuple(perm([[0, 2]], 4).array_form)}
assert {tuple(g.array_form) for g in D4 if g(0) == 3} == {tuple(perm([[0, 3, 2, 1]], 4).array_form),
                                                          tuple(perm([[0, 3], [1, 2]], 4).array_form)}

S4 = elements(PermutationGroup([perm([[0, 1, 2, 3]], 4), perm([[0, 1]], 4)]))
assert len(S4) == 24
P = frozenset({0, 1})
subsets = [frozenset(c) for c in combinations(range(4), 2)]
assert len(subsets) == 6
for Q in subsets:
    assert len([g for g in S4 if on_sets(g, P) == Q]) == 4
stabP = {tuple(g.array_form) for g in S4 if on_sets(g, P) == P}
assert stabP == {tuple(perm(c, 4).array_form) for c in ([], [[0, 1]], [[2, 3]], [[0, 1], [2, 3]])}
done("grp.actions.pair-square-vertices-and-two-subsets")

# --- grp.actions.eg-cube-rotations ------------------------------------------------
# faces: 0 up, 1 down, 2 front, 3 back, 4 left, 5 right
a = perm([[2, 5, 3, 4]], 6)   # quarter turn about the vertical axis
b = perm([[0, 5, 1, 4]], 6)   # quarter turn about the front-back axis
cube = elements(PermutationGroup([a, b]))
assert len(cube) == 24
orbit, stab = orbit_and_stabiliser(cube, 0, on_points)
assert len(orbit) == 6 and len(stab) == 4
vertices = [frozenset(v) for v in product((0, 1), (2, 3), (4, 5))]
edges = [frozenset(e) for e in combinations(range(6), 2) if e not in ((0, 1), (2, 3), (4, 5))]
assert len(vertices) == 8 and len(edges) == 12
orbit, stab = orbit_and_stabiliser(cube, vertices[0], on_sets)
assert orbit == set(vertices) and len(stab) == 3
orbit, stab = orbit_and_stabiliser(cube, edges[0], on_sets)
assert orbit == set(edges) and len(stab) == 2
done("grp.actions.eg-cube-rotations")

# --- grp.actions.eg-grid-under-quarter-turns --------------------------------------
cells = [(i, j) for i in range(3) for j in range(3)]


def turn(cell, k):
    i, j = cell
    for _ in range(k):
        i, j = j, 2 - i
    return (i, j)


orbits = {frozenset(turn(c, k) for k in range(4)) for c in cells}
assert sorted(len(o) for o in orbits) == [1, 4, 4]
assert frozenset({(1, 1)}) in orbits
assert frozenset({(0, 0), (0, 2), (2, 0), (2, 2)}) in orbits
done("grp.actions.eg-grid-under-quarter-turns")

# --- grp.actions.eg-conjugation-in-s4 ---------------------------------------------
t = perm([[0, 1]], 4)
cls = {tuple((g * t * g ** -1).array_form) for g in S4}
assert len(cls) == 6
cent = {tuple(g.array_form) for g in S4 if g * t == t * g}
assert cent == {tuple(perm(c, 4).array_form) for c in ([], [[0, 1]], [[2, 3]], [[0, 1], [2, 3]])}
done("grp.actions.eg-conjugation-in-s4")

# --- grp.actions.false-same-orbit-same-stabiliser ---------------------------------
S3 = elements(PermutationGroup([perm([[0, 1, 2]], 3), perm([[0, 1]], 3)]))
assert len(S3) == 6
st0 = {tuple(g.array_form) for g in S3 if g(0) == 0}
st1 = {tuple(g.array_form) for g in S3 if g(1) == 1}
assert st0 == {(0, 1, 2), (0, 2, 1)} and st1 == {(0, 1, 2), (2, 1, 0)} and st0 != st1
done("grp.actions.false-same-orbit-same-stabiliser")

# --- grp.actions.false-monoid-orbit-stabiliser ------------------------------------
# X = {p, q, r} = {0, 1, 2}; maps written as tuples of images
identity, c_q, c_r = (0, 1, 2), (1, 1, 1), (2, 2, 2)
M = [identity, c_q, c_r]
compose = lambda f, g: tuple(f[g[x]] for x in range(3))
assert all(compose(f, g) in M for f in M for g in M)
orbit_q = {f[1] for f in M}
stab_q = [f for f in M if f[1] == 1]
assert orbit_q == {1, 2} and stab_q == [identity, c_q]
assert len(orbit_q) * len(stab_q) == 4 != len(M) and len(M) % len(orbit_q) != 0
assert len([f for f in M if f[1] == 2]) == 1   # one element carries q to r, two carry q to q
done("grp.actions.false-monoid-orbit-stabiliser")

# --- x.grp.actions.orbit-stabiliser.01 --------------------------------------------
orbit, stab = orbit_and_stabiliser(S4, (0, 1), on_tuples)
assert len(orbit) == 12 == len(list(permutations(range(4), 2)))
assert {tuple(g.array_form) for g in stab} == {(0, 1, 2, 3), (0, 1, 3, 2)}
done("x.grp.actions.orbit-stabiliser.01")

# --- x.grp.actions.orbit-stabiliser.02 --------------------------------------------
rot, refl = perm([[0, 1, 2, 3, 4, 5]], 6), perm([[1, 5], [2, 4]], 6)
D6 = elements(PermutationGroup([rot, refl]))
assert len(D6) == 12
orbit, stab = orbit_and_stabiliser(D6, 0, on_points)
assert len(orbit) == 6 and len(stab) == 2
orbit, stab = orbit_and_stabiliser(D6, frozenset({0, 3}), on_sets)
assert len(orbit) == 3 and len(stab) == 4 and all((g * g).is_Identity for g in stab)
orbit, stab = orbit_and_stabiliser(D6, frozenset({0, 2, 4}), on_sets)
assert len(orbit) == 2 and len(stab) == 6
assert sum(1 for g in stab if g.order() == 2) == 3 and sum(1 for g in stab if g.order() == 3) == 2
done("x.grp.actions.orbit-stabiliser.02")

# --- x.grp.actions.orbit-stabiliser.04 --------------------------------------------
assert not [(x, y) for x in range(8) for y in range(8) if 3 * x + 5 * y == 7]
g = perm([[0, 1, 2], [3, 4, 5, 6, 7]], 8)
assert g.order() == 15 == lcm(3, 5)
C15 = elements(PermutationGroup([g]))
assert len(C15) == 15 and not [x for x in range(8) if all(h(x) == x for h in C15)]
done("x.grp.actions.orbit-stabiliser.04")

# --- x.grp.actions.orbit-stabiliser.05 --------------------------------------------
H = [perm([], 3), perm([[0, 1]], 3)]
assert len({h(0) for h in H}) == 2 and len({h(0) for h in S3}) == 3
done("x.grp.actions.orbit-stabiliser.05")

# --- x.grp.actions.orbit-stabiliser.06 --------------------------------------------
g = perm([[0, 1], [2, 3, 4]], 6)
C6 = elements(PermutationGroup([g]))
assert len(C6) == 6
assert sorted(len({h(x) for h in C6}) for x in (0, 2, 5)) == [1, 2, 3]
assert len({frozenset(h(x) for h in C6) for x in range(6)}) == 3
done("x.grp.actions.orbit-stabiliser.06")

# --- x.grp.actions.orbit-stabiliser.13 --------------------------------------------
S5 = elements(PermutationGroup([perm([[0, 1, 2, 3, 4]], 5), perm([[0, 1]], 5)]))
assert len(S5) == 120
tau = perm([[0, 1], [2, 3]], 5)
cent = [h for h in S5 if h * tau == tau * h]
cls = {tuple((h * tau * h ** -1).array_form) for h in S5}
assert len(cent) == 8 and len(cls) == 15
gens = PermutationGroup([perm([[0, 1]], 5), perm([[2, 3]], 5), perm([[0, 2], [1, 3]], 5)])
assert gens.order() == 8
assert {tuple(h.array_form) for h in gens.generate()} == {tuple(h.array_form) for h in cent}
done("x.grp.actions.orbit-stabiliser.13")

# --- x.grp.actions.orbit-stabiliser.14 --------------------------------------------
def det2(m, p):
    return (m[0] * m[3] - m[1] * m[2]) % p


def det3(m, p):
    a, b, c, d, e, f, g, h, i = m
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % p


for p in (2, 3, 5):
    GL2 = [m for m in product(range(p), repeat=4) if det2(m, p)]
    assert len(GL2) == (p ** 2 - 1) * (p ** 2 - p)
    # m = (a, b, c, d) is the matrix with rows (a, b), (c, d); its first column is (a, c)
    assert len({(m[0], m[2]) for m in GL2}) == p ** 2 - 1
    assert len([m for m in GL2 if (m[0], m[2]) == (1, 0)]) == p * (p - 1)
for p in (2, 3):
    GL3 = [m for m in product(range(p), repeat=9) if det3(m, p)]
    assert len(GL3) == (p ** 3 - 1) * (p ** 3 - p) * (p ** 3 - p ** 2)
    assert len([m for m in GL3 if (m[0], m[3], m[6]) == (1, 0, 0)]) == p ** 2 * (p ** 2 - 1) * (p ** 2 - p)
done("x.grp.actions.orbit-stabiliser.14")

# --- x.grp.actions.orbit-stabiliser.16 --------------------------------------------
solutions = {(n, x, y) for n in range(1, 200) for x in range(2, n + 1) for y in range(2, x + 1)
             if n % x == 0 and n % y == 0 and x * y + n * y + n * x == n * x * y}
assert solutions == {(3, 3, 3), (4, 4, 2), (6, 3, 2)}
classes = lambda G: len({frozenset(tuple((h * x * h ** -1).array_form) for h in G) for x in G})
assert classes(S3) == 3
C3 = elements(PermutationGroup([perm([[0, 1, 2]], 3)]))
assert classes(C3) == 3 and classes(C6) == 6
done("x.grp.actions.orbit-stabiliser.16 (arithmetic and class counts only)")
