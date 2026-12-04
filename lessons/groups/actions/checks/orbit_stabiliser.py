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


def after(*gs):
    """The lesson's product g1 g2 ... gn: apply gn first and g1 last.

    sympy's a * b applies a first, the opposite of the lesson's convention, so the factors are reversed.
    """
    out = gs[-1]
    for g in reversed(gs[:-1]):
        out = out * g
    return out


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
# the products as the lesson writes them (right to left): rs = (1 2)(3 4), r^2 s = (1 3), r^3 s = (1 4)(2 3)
assert after(r, r) == perm([[0, 2], [1, 3]], 4) and after(r, r, r) == perm([[0, 3, 2, 1]], 4)
assert after(r, s) == perm([[0, 1], [2, 3]], 4)
assert after(r, r, s) == perm([[0, 2]], 4)
assert after(r, r, r, s) == perm([[0, 3], [1, 2]], 4)
# the rows of the table are the left cosets H, rH, r^2 H, r^3 H of H = {e, s}
power = perm([], 4)
for target in range(4):
    assert {tuple(after(power, h).array_form) for h in stab0} == {tuple(g.array_form) for g in D4 if g(0) == target}
    power = after(r, power)

S4 = elements(PermutationGroup([perm([[0, 1, 2, 3]], 4), perm([[0, 1]], 4)]))
assert len(S4) == 24
P = frozenset({0, 1})
subsets = [frozenset(c) for c in combinations(range(4), 2)]
assert len(subsets) == 6
for Q in subsets:
    assert len([g for g in S4 if on_sets(g, P) == Q]) == 4
stabP = {tuple(g.array_form) for g in S4 if on_sets(g, P) == P}
assert stabP == {tuple(perm(c, 4).array_form) for c in ([], [[0, 1]], [[2, 3]], [[0, 1], [2, 3]])}
# the permutations sending P to Q are tau H for any one tau sending P to Q, H the stabiliser of P
HP = [g for g in S4 if on_sets(g, P) == P]
for Q in subsets:
    senders = {tuple(g.array_form) for g in S4 if on_sets(g, P) == Q}
    for tau in S4:
        if on_sets(tau, P) == Q:
            assert {tuple(after(tau, h).array_form) for h in HP} == senders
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
assert orbit == set(vertices) and len(stab) == 3 and sorted(g.order() for g in stab) == [1, 3, 3]
assert len(cube) == len(orbit) * len(stab) == 8 * 3
orbit, stab = orbit_and_stabiliser(cube, edges[0], on_sets)
assert orbit == set(edges) and len(stab) == 2 and sorted(g.order() for g in stab) == [1, 2]
assert len(cube) == len(orbit) * len(stab) == 12 * 2
# both actions are transitive, so every vertex has a stabiliser of 3 elements and every edge one of 2
assert all(len(orbit_and_stabiliser(cube, x, on_sets)[1]) == 3 for x in vertices)
assert all(len(orbit_and_stabiliser(cube, x, on_sets)[1]) == 2 for x in edges)

# The same group in coordinates, as in the text: vertices at (+-1, +-1, +-1), a rotation as a 3 x 3 integer matrix.
def mat_mul(m, n):
    return tuple(tuple(sum(m[i][k] * n[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def mat_vec(m, v):
    return tuple(sum(m[i][k] * v[k] for k in range(3)) for i in range(3))


def det(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
turn_z = ((0, -1, 0), (1, 0, 0), (0, 0, 1))    # quarter turn about the vertical axis
turn_x = ((1, 0, 0), (0, 0, -1), (0, 1, 0))    # quarter turn about a horizontal axis through face centres
rot = {I3}
frontier = [I3]
while frontier:
    m = frontier.pop()
    for gen in (turn_z, turn_x):
        n = mat_mul(gen, m)
        if n not in rot:
            rot.add(n)
            frontier.append(n)
assert len(rot) == 24 and all(det(m) == 1 for m in rot)
corners = set(product((1, -1), repeat=3))
assert all({mat_vec(m, c) for c in corners} == corners for m in rot)     # each carries the cube to itself
# the two quarter turns as the text writes them: (a, b, c) -> (-b, a, c) and (a, b, c) -> (a, -c, b)
assert mat_vec(turn_z, (2, 3, 5)) == (-3, 2, 5) and mat_vec(turn_x, (2, 3, 5)) == (2, -5, 3)
assert {mat_vec(turn_z, c) for c in corners} == corners and {mat_vec(turn_x, c) for c in corners} == corners
# faces as (coordinate index, sign); the face images claimed in the orbit paragraph
face = lambda i, s: frozenset(c for c in corners if c[i] == s)
img = lambda m, f: frozenset(mat_vec(m, c) for c in f)
top = face(2, 1)
assert mat_vec(turn_z, (0, 0, 1)) == (0, 0, 1)                           # the vertical axis is the line OC
assert img(turn_x, top) == face(1, -1) and img(turn_x, img(turn_x, top)) == face(2, -1)
side = face(1, -1)
assert [img(m, side) for m in (turn_z, mat_mul(turn_z, turn_z), mat_mul(turn_z, mat_mul(turn_z, turn_z)))] == \
    [face(0, 1), face(1, 1), face(0, -1)]
# the stabiliser of the top face is the four powers of the quarter turn about the vertical axis
powers_z = {I3, turn_z, mat_mul(turn_z, turn_z), mat_mul(turn_z, mat_mul(turn_z, turn_z))}
assert len(powers_z) == 4 and {m for m in rot if img(m, top) == top} == powers_z
v = (1, 1, 1)
# the other ends of the three edges at v lie in the plane a + b + c = 1, perpendicular to Ov,
# and form an equilateral triangle of side 2 sqrt 2 centred at (1/3, 1/3, 1/3), on Ov
ends = [(-1, 1, 1), (1, -1, 1), (1, 1, -1)]
assert all(c in corners and sum(x != y for x, y in zip(c, v)) == 1 for c in ends)
assert all(sum(c) == 1 for c in ends)                                     # normal (1, 1, 1) is the direction of Ov
assert all(sum((x - y) ** 2 for x, y in zip(c, d)) == 8 for c, d in combinations(ends, 2))
assert tuple(sum(c[i] for c in ends) for i in range(3)) == (1, 1, 1)      # 3 times the centre (1/3, 1/3, 1/3)
third = ((0, 0, 1), (1, 0, 0), (0, 1, 0))      # (a, b, c) -> (c, a, b)
assert mat_vec(third, (2, 3, 5)) == (5, 2, 3) and mat_mul(third, mat_mul(third, third)) == I3 and third != I3
stab_v = {m for m in rot if mat_vec(m, v) == v}
assert stab_v == {I3, third, mat_mul(third, third)}
assert {mat_vec(m, v) for m in rot} == corners and len(corners) == 8 == 24 // len(stab_v)
edge = frozenset({(1, 1, 1), (1, 1, -1)})
half = ((0, 1, 0), (1, 0, 0), (0, 0, -1))      # (a, b, c) -> (b, a, -c)
assert mat_vec(half, (2, 3, 5)) == (3, 2, -5) and mat_mul(half, half) == I3 and half != I3
assert mat_vec(half, (1, 1, 0)) == (1, 1, 0)   # it fixes the midpoint of the edge
image = lambda m, e: frozenset(mat_vec(m, c) for c in e)
stab_e = {m for m in rot if image(m, edge) == edge}
assert stab_e == {I3, half}
cube_edges = {frozenset({c, d}) for c in corners for d in corners if sum(x != y for x, y in zip(c, d)) == 1}
assert len(cube_edges) == 12 and {image(m, edge) for m in rot} == cube_edges and 12 == 24 // len(stab_e)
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
assert [f for f in M if f[1] == 2] == [c_r] and len([f for f in M if f[1] == 1]) == 2
# the lemma fails for h = c_q: the identity carries q to c_q . q = q but is not in c_q M_q = {c_q}
assert c_q[1] == 1 and identity[1] == c_q[1]
assert {compose(c_q, k) for k in stab_q} == {c_q} and identity not in {compose(c_q, k) for k in stab_q}
# cancellation fails for h = c_r: c_r o id = c_r o c_q = c_r, so the translate c_r M_q has one element
assert compose(c_r, identity) == compose(c_r, c_q) == c_r
assert {compose(c_r, k) for k in stab_q} == {c_r} and len(stab_q) == 2
# with h = id over q and h = c_r over r the lemma's conclusion holds for both piles
pile = lambda y: {f for f in M if f[1] == y}
assert pile(1) == {compose(identity, k) for k in stab_q} == set(stab_q)
assert pile(2) == {compose(c_r, k) for k in stab_q} == {c_r}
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
assert all(len(G) % 2 == 0 and len(G) % 3 == 0 for G in (C6, S3)) and not [n for n in range(1, 6) if n % 2 == 0 and n % 3 == 0]
A3 = frozenset(tuple(h.array_form) for h in S3 if h.is_even)
coset = lambda g, c: frozenset(tuple(after(g, Permutation(list(k))).array_form) for k in c)
assert len(A3) == 3 and len({h(0) for h in S3}) == 3 and len({coset(h, A3) for h in S3}) == 2
done("x.grp.actions.orbit-stabiliser.06")

# --- x.grp.actions.orbit-stabiliser.07 (the remark on Exercise 9, one instance) ---
# G = S_4 acting on the left cosets of H = D_4: g fixes aH exactly when g is in a H a^{-1}.
key = lambda g: tuple(g.array_form)
left_coset = lambda a, sub: frozenset(key(after(a, h)) for h in sub)
cosets_of_D4 = {left_coset(a, D4) for a in S4}
assert len(cosets_of_D4) == 3
for g in S4:
    for a in S4:
        fixes = left_coset(after(g, a), D4) == left_coset(a, D4)
        assert fixes == (key(g) in {key(after(a, h, a ** -1)) for h in D4})
in_a_conjugate = {key(after(a, h, a ** -1)) for a in S4 for h in D4}
fixes_no_coset = {key(g) for g in S4 if all(left_coset(after(g, a), D4) != left_coset(a, D4) for a in S4)}
assert fixes_no_coset == {key(g) for g in S4} - in_a_conjugate and len(fixes_no_coset) == 8
done("x.grp.actions.orbit-stabiliser.07 (one instance of the remark on cosets only)")

# --- x.grp.actions.orbit-stabiliser.08 (instances only) ----------------------------
# H x K acts on G by (h, k) . g = h g k^{-1}; the orbit of e is HK, its stabiliser is {(h, h) : h in H n K}.
S3_in_S4 = [g for g in S4 if g(3) == 3]
V = elements(PermutationGroup([perm([[0, 1]], 4), perm([[2, 3]], 4)]))
e4 = perm([], 4)
for Hs, Ks, meet, size in ((D4, S3_in_S4, 2, 24), (V, S3_in_S4, 2, 12), (V, D4, 2, 16)):
    act = lambda hk, g: after(hk[0], g, hk[1] ** -1)
    pairs = [(h, k) for h in Hs for k in Ks]
    for (h, k) in pairs:                               # the two axioms, on every pair and a few points
        for (h2, k2) in pairs[:7]:
            for g in S4[:5]:
                assert act((after(h, h2), after(k, k2)), g) == act((h, k), act((h2, k2), g))
    assert all(act((e4, e4), g) == g for g in S4)
    HK = {key(after(h, k)) for h in Hs for k in Ks}
    both = {key(h) for h in Hs} & {key(k) for k in Ks}
    assert {key(act(hk, e4)) for hk in pairs} == HK
    stab = [(h, k) for (h, k) in pairs if act((h, k), e4) == e4]
    assert {(key(h), key(k)) for (h, k) in stab} == {(x, x) for x in both}
    assert len(both) == meet and len(HK) == size
    assert len(Hs) * len(Ks) == len(HK) * len(both)    # statement 2 for this action: the product formula
    assert len({left_coset(h, Ks) for h in Hs}) == len(Hs) // len(both)   # part (a) of the exercise
# in the second instance HK is not a subgroup, and the count still holds
VK = {key(after(h, k)) for h in V for k in S3_in_S4}
assert any(key(after(Permutation(list(x)), Permutation(list(y)))) not in VK for x in VK for y in VK)
done("x.grp.actions.orbit-stabiliser.08 (instances of the two actions only)")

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

# --- x.grp.actions.orbit-stabiliser.14 (instances only) ---------------------------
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
done("x.grp.actions.orbit-stabiliser.14 (instances for p = 2, 3, 5 and n = 2, and p = 2, 3 and n = 3, only)")

# --- x.grp.actions.orbit-stabiliser.16 --------------------------------------------
solutions = {(n, x, y) for n in range(1, 200) for x in range(2, n + 1) for y in range(2, x + 1)
             if n % x == 0 and n % y == 0 and x * y + n * y + n * x == n * x * y}
assert solutions == {(3, 3, 3), (4, 4, 2), (6, 3, 2)}
classes = lambda G: len({frozenset(tuple((h * x * h ** -1).array_form) for h in G) for x in G})
assert classes(S3) == 3
C3 = elements(PermutationGroup([perm([[0, 1, 2]], 3)]))
assert classes(C3) == 3 and classes(C6) == 6
done("x.grp.actions.orbit-stabiliser.16 (arithmetic and class counts only)")
