"""Checks of the concrete claims in 04-actions-on-cosets.md.

Run from the cluster directory: python3 checks/actions_on_cosets.py
Plain Python; no package beyond the standard library is needed.

A finite group is a pair (elements, mul). A permutation of n points is a tuple p with p[i] the
image of i; points are numbered from 0 here and from 1 in the lesson, and `cyc` takes the
lesson's cycles written with points 1..n. `pmul(a, b)` is the lesson's product ab: apply b first.
A G-set is a pair (points, act) with act(g, x) the image of the point x under g.
"""
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def done(unit):
    print("ok", unit)


# --- permutations ------------------------------------------------------------------
def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(*ps):
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[i] for i in out)
    return out


def closure(gens, mul, e):
    seen, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return frozenset(seen)


def perm_group(n, *gens):
    return closure(list(gens), pmul, tuple(range(n)))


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


# --- generic group machinery ---------------------------------------------------------
class Group:
    def __init__(self, elements, mul):
        self.el = frozenset(elements)
        self.mul = mul
        self.e = next(x for x in self.el if all(mul(x, y) == y for y in self.el))
        self.inv = {x: next(y for y in self.el if mul(x, y) == self.e) for x in self.el}

    def __len__(self):
        return len(self.el)

    def conj(self, H, a):
        """a H a^{-1}"""
        return frozenset(self.mul(self.mul(a, h), self.inv[a]) for h in H)

    def lcoset(self, a, H):
        return frozenset(self.mul(a, h) for h in H)

    def rcoset(self, H, a):
        return frozenset(self.mul(h, a) for h in H)

    def left_cosets(self, H):
        return frozenset(self.lcoset(a, H) for a in self.el)

    def right_cosets(self, H):
        return frozenset(self.rcoset(H, a) for a in self.el)

    def sub(self, gens):
        return closure(list(gens), self.mul, self.e)

    def subgroups(self):
        found = {self.sub([])}
        frontier = list(found)
        while frontier:
            H = frontier.pop()
            for g in self.el - H:
                K = self.sub(list(H) + [g])
                if K not in found:
                    found.add(K)
                    frontier.append(K)
        return found

    def normaliser(self, H):
        return frozenset(a for a in self.el if self.conj(H, a) == H)

    def core(self, H):
        out = frozenset(self.el)
        for a in self.el:
            out &= self.conj(H, a)
        return out

    def is_normal(self, H):
        return self.normaliser(H) == self.el

    def conj_classes_of_subgroups(self):
        left, out = set(self.subgroups()), []
        while left:
            H = min(left, key=lambda K: (len(K), sorted(map(str, K))))
            cls = frozenset(self.conj(H, a) for a in self.el)
            left -= cls
            out.append(cls)
        return sorted(out, key=lambda c: len(next(iter(c))))

    def coset_gset(self, H):
        return (self.left_cosets(H), lambda g, C: self.lcoset(g, C))

    def product_set(self, A, B):
        return frozenset(self.mul(a, b) for a in A for b in B)


# --- G-sets ---------------------------------------------------------------------------
def is_action(G, X):
    pts, act = X
    assert all(act(G.e, x) == x for x in pts)
    for g in G.el:
        for h in G.el:
            for x in pts:
                assert act(G.mul(g, h), x) == act(g, act(h, x))
    return True


def orbits(G, X):
    pts, act = X
    left, out = set(pts), []
    while left:
        x = next(iter(left))
        o = frozenset(act(g, x) for g in G.el)
        left -= o
        out.append(o)
    return out


def stab(G, X, x):
    return frozenset(g for g in G.el if X[1](g, x) == x)


def kernel(G, X):
    return frozenset(g for g in G.el if all(X[1](g, x) == x for x in X[0]))


def fixed(G, X, H):
    return frozenset(x for x in X[0] if all(X[1](h, x) == x for h in H))


def is_equivariant(G, X, Y, f):
    return all(f[X[1](g, x)] == Y[1](g, f[x]) for g in G.el for x in X[0])


def equivariant_maps(G, X, Y):
    """Every equivariant map X -> Y, by brute force over all maps (small sets only)."""
    xs, ys = sorted(X[0], key=str), sorted(Y[0], key=str)
    out = []
    for images in product(ys, repeat=len(xs)):
        f = dict(zip(xs, images))
        if is_equivariant(G, X, Y, f):
            out.append(f)
    return out


def isomorphisms(G, X, Y):
    xs, ys = sorted(X[0], key=str), sorted(Y[0], key=str)
    if len(xs) != len(ys):
        return []
    out = []
    for images in permutations(ys):
        f = dict(zip(xs, images))
        if is_equivariant(G, X, Y, f):
            out.append(f)
    return out


def orbit_type_count(G, X):
    """For each conjugacy class of subgroups, the number of orbits of X of that type."""
    count = {}
    for o in orbits(G, X):
        x = next(iter(o))
        cls = frozenset(G.conj(stab(G, X, x), a) for a in G.el)
        count[cls] = count.get(cls, 0) + 1
    return count


def disjoint_union(*Xs):
    pts = frozenset((i, x) for i, X in enumerate(Xs) for x in X[0])
    return (pts, lambda g, p: (p[0], Xs[p[0]][1](g, p[1])))


# --- the groups of the lesson ----------------------------------------------------------
S3 = Group(perm_group(3, cyc(3, [1, 2]), cyc(3, [1, 2, 3])), pmul)
r, s = cyc(4, [1, 2, 3, 4]), cyc(4, [2, 4])
D4 = Group(perm_group(4, r, s), pmul)
S4 = Group(perm_group(4, cyc(4, [1, 2]), cyc(4, [1, 2, 3, 4])), pmul)
A4 = Group(frozenset(p for p in S4.el if sum(k - 1 for k in cycle_type(p)) % 2 == 0), pmul)
e3, e4 = tuple(range(3)), tuple(range(4))
t12, t13, t23 = cyc(3, [1, 2]), cyc(3, [1, 3]), cyc(3, [2, 3])
c123, c132 = cyc(3, [1, 2, 3]), cyc(3, [1, 3, 2])
r2 = pmul(r, r)
r3 = pmul(r, r2)


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8 = Group([tuple(sg * (1 if j == i else 0) for j in range(4)) for i in range(4) for sg in (1, -1)], qmul)
qone, qm1, qi, qj, qk = (1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
assert qmul(qi, qj) == qk and qmul(qi, qi) == qm1

V4 = Group([(x, y) for x in (0, 1) for y in (0, 1)], lambda u, v: ((u[0] + v[0]) % 2, (u[1] + v[1]) % 2))
va, vb, vc = (1, 0), (0, 1), (1, 1)

for G in (S3, D4, S4, A4, Q8, V4):
    assert len(G.el) in (4, 6, 8, 12, 24)
assert len(S3) == 6 and len(D4) == 8 and len(S4) == 24 and len(A4) == 12 and len(Q8) == 8

# --- the coset action itself, on every subgroup of S_3, D_4, A_4, S_4, Q_8, V_4 --------------
# Instances of grp.actions.coset-action and grp.actions.right-cosets-need-the-inverse; they do
# not earn the mark `script` for the general statements.
for G in (S3, D4, A4, S4, Q8, V4):
    for H in G.subgroups():
        X = G.coset_gset(H)
        assert len(X[0]) * len(H) == len(G)
        for C in X[0]:                          # mu_a is well defined on cosets and a permutation
            for a in G.el:
                assert G.lcoset(a, C) in X[0]
        assert is_action(G, X)
        assert len(orbits(G, X)) == 1
        for a in G.el:
            assert stab(G, X, G.lcoset(a, H)) == G.conj(H, a)
        assert kernel(G, X) == G.core(H)
        # the core is the largest normal subgroup inside H
        normal_inside = [N for N in G.subgroups() if N <= H and G.is_normal(N)]
        assert G.core(H) in normal_inside and all(N <= G.core(H) for N in normal_inside)
        # right cosets with the inverse; inversion matches the two actions
        R = (G.right_cosets(H), lambda g, C: frozenset(G.mul(c, G.inv[g]) for c in C))
        assert is_action(G, R)
        iota = {C: frozenset(G.inv[c] for c in C) for C in X[0]}
        assert set(iota.values()) == set(R[0]) and is_equivariant(G, X, R, iota)
        # Ha -> Hga is well defined for every g exactly when H is normal
        well_defined = all(len({G.rcoset(H, G.mul(g, a)) for a in C}) == 1
                           for g in G.el for C in G.right_cosets(H))
        assert well_defined == G.is_normal(H)
print("instances of the coset action and of the right-coset action: every subgroup of S3, D4, A4, S4, Q8, V4")

# --- grp.actions.pair-cosets-of-s3-and-d4 --------------------------------------------------
H = frozenset([e3, t12])
X = S3.coset_gset(H)
assert pmul(t13, t12) == c123 and pmul(t23, t12) == c132
assert set(X[0]) == {H, frozenset([t13, c123]), frozenset([t23, c132])}
label = {C: {g[2] for g in C} for C in X[0]}
assert all(len(v) == 1 for v in label.values())                     # each coset sends 3 to one point
lab = {C: next(iter(v)) for C, v in label.items()}
assert lab[H] == 2 and lab[frozenset([t13, c123])] == 0 and lab[frozenset([t23, c132])] == 1
for g in S3.el:                                                      # the action on labels is g itself
    for C in X[0]:
        assert lab[S3.lcoset(g, C)] == g[lab[C]]
assert kernel(S3, X) == {e3}
Hs = frozenset([e4, s])
Xs = D4.coset_gset(Hs)
rs, r2s, r3s = pmul(r, s), pmul(r2, s), pmul(r3, s)
assert rs == cyc(4, [1, 2], [3, 4]) and r2s == cyc(4, [1, 3]) and r3s == cyc(4, [1, 4], [2, 3])
assert r3 == cyc(4, [1, 4, 3, 2]) and r2 == cyc(4, [1, 3], [2, 4])
assert set(Xs[0]) == {Hs, frozenset([r, rs]), frozenset([r2, r2s]), frozenset([r3, r3s])}
labs = {C: {g[0] for g in C} for C in Xs[0]}
assert all(len(v) == 1 for v in labs.values())
labs = {C: next(iter(v)) for C, v in labs.items()}
for g in D4.el:
    for C in Xs[0]:
        assert labs[D4.lcoset(g, C)] == g[labs[C]]
assert kernel(D4, Xs) == {e4}
assert D4.conj(Hs, r) == {e4, r2s} and D4.conj(Hs, r2) == Hs
Z = frozenset([e4, r2])
Xz = D4.coset_gset(Z)
assert set(Xz[0]) == {Z, frozenset([r, r3]), frozenset([s, r2s]), frozenset([rs, r3s])}
assert kernel(D4, Xz) == Z
assert all(D4.mul(g, g) in Z for g in D4.el)                         # the image is V_4 acting regularly
assert all(stab(D4, Xz, C) == Z for C in Xz[0])                      # Z normal: every stabiliser is Z
for g in D4.el - Z:                                                  # so g fixes no coset, and swaps them in two pairs
    assert not fixed(D4, Xz, [g])
    assert all(Xz[1](g, Xz[1](g, C)) == C for C in Xz[0])
done("grp.actions.pair-cosets-of-s3-and-d4")

# --- the remark after the proof of grp.actions.automorphisms-of-a-coset-space ----------------------
# G = {x -> 2^k x + c} on Z[1/2], H = integer translations, b(x) = x/2. A map is a pair (m, c) with
# m = 2^k, acting by x -> m x + c; composition (m, c)(m', c') = (m m', m c' + c). Checked on a window.
def amul(f, g):
    return (f[0] * g[0], f[0] * g[1] + f[1])


def ainv(f):
    return (1 / f[0], -f[1] / f[0])


t = lambda n: (Fraction(1), Fraction(n))
bmap = (Fraction(1, 2), Fraction(0))
for n in range(-20, 21):
    assert amul(ainv(bmap), amul(t(n), bmap)) == t(2 * n)                  # b^{-1} t_n b = t_{2n}
assert amul(ainv(bmap), amul(t(1), bmap)) == t(2)
assert amul(bmap, amul(t(1), ainv(bmap))) == t(Fraction(1, 2))             # b t_1 b^{-1} = t_{1/2}, not in H
assert amul(ainv(bmap), amul(t(Fraction(1, 2)), bmap)) == t(1)            # so t_{1/2} b H = b H
print("instance for grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser: the affine group of Z[1/2], on a window")

# --- grp.actions.eg-transitive-actions-of-s3 ------------------------------------------------
classes = S3.conj_classes_of_subgroups()
assert [len(c) for c in classes] == [1, 3, 1, 1]
assert [len(next(iter(c))) for c in classes] == [1, 2, 3, 6]
A3 = frozenset([e3, c123, c132])
assert len(S3.left_cosets(A3)) == 2 and kernel(S3, S3.coset_gset(A3)) == A3
assert kernel(S3, S3.coset_gset(frozenset([e3]))) == {e3}
assert kernel(S3, S3.coset_gset(S3.el)) == S3.el
# the action on cosets of <(1 2)> is isomorphic to the action on {1,2,3}
P3 = (frozenset(range(3)), lambda g, i: g[i])
assert len(isomorphisms(S3, X, P3)) == 1
done("grp.actions.eg-transitive-actions-of-s3")


# --- grp.actions.eg-cube-and-its-coset-spaces ---------------------------------------------
def mat_mul(m, n):
    return tuple(tuple(sum(m[i][k] * n[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def mat_vec(m, v):
    return tuple(sum(m[i][k] * v[k] for k in range(3)) for i in range(3))


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


signed_perms = []
for p in permutations(range(3)):
    for sg in product((1, -1), repeat=3):
        m = tuple(tuple(sg[i] if j == p[i] else 0 for j in range(3)) for i in range(3))
        signed_perms.append(m)
Cube = Group([m for m in signed_perms if det3(m) == 1], mat_mul)
assert len(Cube) == 24
vertices = frozenset(product((1, -1), repeat=3))
faces = frozenset(tuple(sg if j == i else 0 for j in range(3)) for i in range(3) for sg in (1, -1))
edges = frozenset(v for v in product((1, -1, 0), repeat=3) if v.count(0) == 1)
neg = lambda v: tuple(-x for x in v)
diagonals = frozenset(frozenset([v, neg(v)]) for v in vertices)
axes = frozenset(frozenset([f, neg(f)]) for f in faces)
on_pts = lambda m, v: mat_vec(m, v)
on_pairs = lambda m, d: frozenset(mat_vec(m, v) for v in d)
gsets = {"faces": (faces, on_pts), "vertices": (vertices, on_pts), "edges": (edges, on_pts),
         "diagonals": (diagonals, on_pairs), "axes": (axes, on_pairs)}
sizes = {k: (len(Y[0]), len(stab(Cube, Y, next(iter(Y[0]))))) for k, Y in gsets.items()}
assert sizes == {"faces": (6, 4), "vertices": (8, 3), "edges": (12, 2), "diagonals": (4, 6), "axes": (3, 8)}
for Y in gsets.values():
    assert len(orbits(Cube, Y)) == 1
v0 = (1, 1, 1)
Sv = stab(Cube, gsets["vertices"], v0)
Sd = stab(Cube, gsets["diagonals"], frozenset([v0, neg(v0)]))
assert Sv < Sd
# the stabiliser of a face is cyclic of order 4, that of a diagonal is not abelian (it is S_3)
f0 = (0, 0, 1)
Sf = stab(Cube, gsets["faces"], f0)
assert any(len(Cube.sub([g])) == 4 for g in Sf)
assert any(Cube.mul(a, b) != Cube.mul(b, a) for a in Sd for b in Sd)
# vertex -> diagonal through it: the only equivariant map, and it is 2-to-1
vd = {v: frozenset([v, neg(v)]) for v in vertices}
assert is_equivariant(Cube, gsets["vertices"], gsets["diagonals"], vd)
assert len(fixed(Cube, gsets["diagonals"], Sv)) == 1
# face -> axis: equivariant and 2-to-1
assert is_equivariant(Cube, gsets["faces"], gsets["axes"], {f: frozenset([f, neg(f)]) for f in faces})
# no equivariant map from vertices to faces, nor from faces to diagonals, nor from vertices to edges
assert len(fixed(Cube, gsets["faces"], Sv)) == 0
assert len(fixed(Cube, gsets["diagonals"], Sf)) == 0
assert len(fixed(Cube, gsets["edges"], Sv)) == 0
# automorphisms of the vertex action: N(Sv)/Sv has order 2, and the antipodal map is one
N = Cube.normaliser(Sv)
assert N == Sd and len(N) // len(Sv) == 2
assert fixed(Cube, gsets["vertices"], Sv) == {v0, neg(v0)}               # an order-3 rotation in Sv fixes only v0, -v0
for a in Cube.el:                                                        # a Sv a^{-1} is the stabiliser of a v0
    assert Cube.conj(Sv, a) == stab(Cube, gsets["vertices"], mat_vec(a, v0))
for w in vertices:                                                       # equal stabilisers exactly on one diagonal
    assert (stab(Cube, gsets["vertices"], w) == Sv) == (w in (v0, neg(v0)))
assert len({Cube.conj(Sv, a) for a in Cube.el}) == 4
assert is_equivariant(Cube, gsets["vertices"], gsets["vertices"], {v: neg(v) for v in vertices})
assert len(fixed(Cube, gsets["vertices"], Sv)) == 2
# the action on the three axes: kernel of order 4, image of order 6
assert len(kernel(Cube, gsets["axes"])) == 4
done("grp.actions.eg-cube-and-its-coset-spaces")

# --- grp.actions.eg-conjugacy-class-as-coset-space --------------------------------------------
transp = frozenset([t12, t13, t23])
conj_act = (transp, lambda g, x: pmul(g, x, S3.inv[g]))
assert is_action(S3, conj_act)
third = {x: next(i for i in range(3) if x[i] == i) for x in transp}
assert third[t12] == 2
isos = isomorphisms(S3, conj_act, P3)
assert len(isos) == 1 and isos[0] == third
done("grp.actions.eg-conjugacy-class-as-coset-space")


# --- grp.actions.eg-lines-in-the-plane -------------------------------------------------------
def gl2(p):
    mats = [((a, b), (c, d)) for a in range(p) for b in range(p) for c in range(p) for d in range(p)
            if (a * d - b * c) % p]
    mul = lambda m, n: tuple(tuple(sum(m[i][k] * n[k][j] for k in range(2)) % p for j in range(2))
                             for i in range(2))
    return Group(mats, mul)


for p in (2, 3, 5):
    G = gl2(p)
    assert len(G) == (p * p - 1) * (p * p - p)
    vecs = [(x, y) for x in range(p) for y in range(p) if (x, y) != (0, 0)]
    line = lambda v: frozenset(((t * v[0]) % p, (t * v[1]) % p) for t in range(1, p))
    lines = frozenset(line(v) for v in vecs)
    assert len(lines) == p + 1
    act = lambda m, L: frozenset(((m[0][0] * x + m[0][1] * y) % p, (m[1][0] * x + m[1][1] * y) % p) for x, y in L)
    Lset = (lines, act)
    assert len(orbits(G, Lset)) == 1
    B = stab(G, Lset, line((1, 0)))
    assert B == frozenset(m for m in G.el if m[1][0] == 0) and len(B) == p * (p - 1) ** 2
    scalars = frozenset(m for m in G.el if m[0][1] == m[1][0] == 0 and m[0][0] == m[1][1])
    assert kernel(G, Lset) == scalars == G.core(B) and len(scalars) == p - 1
    if p <= 3:
        assert len(isomorphisms(G, G.coset_gset(B), Lset)) == 1
    assert len(G) // len(scalars) == {2: 6, 3: 24, 5: 120}[p]
done("grp.actions.eg-lines-in-the-plane")

# --- grp.actions.false-kernel-of-coset-action-is-h -----------------------------------------
assert kernel(S3, X) == {e3} != H and S3.core(H) == {e3}
assert len(S3) // len(S3.core(H)) == 6
done("grp.actions.false-kernel-of-coset-action-is-h")

# --- grp.actions.false-left-multiplication-on-right-cosets --------------------------------------
assert S3.rcoset(H, e3) == S3.rcoset(H, t12) == H
assert S3.rcoset(H, t13) == {t13, c132}
assert pmul(t13, t12) == c123 and S3.rcoset(H, c123) != S3.rcoset(H, t13)
assert pmul(t12, t13) == c132
done("grp.actions.false-left-multiplication-on-right-cosets")

# --- grp.actions.false-isomorphic-stabilisers-isomorphic-actions ------------------------------
Va, Vb = frozenset([(0, 0), va]), frozenset([(0, 0), vb])
assert kernel(V4, V4.coset_gset(Va)) == Va and kernel(V4, V4.coset_gset(Vb)) == Vb
assert not isomorphisms(V4, V4.coset_gset(Va), V4.coset_gset(Vb))
assert not isomorphisms(D4, Xs, Xz)
done("grp.actions.false-isomorphic-stabilisers-isomorphic-actions")

# --- grp.actions.false-isomorphism-of-actions-is-unique ---------------------------------------
C2 = Group([0, 1], lambda a, b: (a + b) % 2)
reg2 = (frozenset([0, 1]), lambda g, x: (g + x) % 2)
assert len(isomorphisms(C2, reg2, reg2)) == 2
done("grp.actions.false-isomorphism-of-actions-is-unique")

# --- grp.actions.false-equal-fixed-point-counts-isomorphic --------------------------------------
Vc = frozenset([(0, 0), vc])
one = (frozenset([0]), lambda g, x: x)
Xv = disjoint_union(V4.coset_gset(Va), V4.coset_gset(Vb), V4.coset_gset(Vc))
Yv = disjoint_union(V4.coset_gset(frozenset([(0, 0)])), one, one)
assert len(Xv[0]) == len(Yv[0]) == 6
for g in V4.el:
    assert len(fixed(V4, Xv, [g])) == len(fixed(V4, Yv, [g])) == (6 if g == (0, 0) else 2)
assert sorted(map(len, orbits(V4, Xv))) == [2, 2, 2] and sorted(map(len, orbits(V4, Yv))) == [1, 1, 4]
assert len(fixed(V4, Xv, V4.el)) == 0 and len(fixed(V4, Yv, V4.el)) == 2
done("grp.actions.false-equal-fixed-point-counts-isomorphic")

# --- grp.actions.false-there-is-always-an-equivariant-map ----------------------------------
assert not equivariant_maps(C2, one, reg2)
assert len(equivariant_maps(C2, reg2, one)) == 1
done("grp.actions.false-there-is-always-an-equivariant-map")

# --- grp.actions.false-transitive-action-of-every-divisor-size ------------------------------
assert not any(len(K) == 6 for K in A4.subgroups())
assert sorted({len(A4) // len(K) for K in A4.subgroups()}) == [1, 3, 4, 6, 12]
done("grp.actions.false-transitive-action-of-every-divisor-size")

# --- grp.actions.false-large-subgroup-is-transitive -------------------------------------------
K3 = frozenset(g for g in S4.el if g[3] == 3)
Hbad = S4.sub([cyc(4, [1, 2]), cyc(4, [3, 4])])
assert len(Hbad) == 4 and len(Hbad) * len(K3) == 24 and len(Hbad & K3) == 2
assert len(S4.product_set(Hbad, K3)) == 12
P4 = (frozenset(range(4)), lambda g, i: g[i])
assert sorted(map(len, orbits(Group(Hbad, pmul), P4))) == [2, 2]
done("grp.actions.false-large-subgroup-is-transitive")

# --- exercises ---------------------------------------------------------------------------------
# 01: Q_8
subsQ = Q8.subgroups()
assert len(subsQ) == 6 and all(Q8.is_normal(K) for K in subsQ)
assert sorted(len(Q8) // len(K) for K in subsQ) == [1, 2, 2, 2, 4, 8]
for K in subsQ:
    assert kernel(Q8, Q8.coset_gset(K)) == K
Zq = frozenset([qone, qm1])
Xq = Q8.coset_gset(Zq)
assert all(Q8.mul(g, g) in Zq for g in Q8.el) and all(len(stab(Q8, Xq, C)) == 2 for C in Xq[0])
assert [len(c) for c in Q8.conj_classes_of_subgroups()] == [1] * 6
done("x.grp.actions.actions-on-cosets.01")

# 02
assert all(S3.lcoset(h, H) == H for h in H)
assert S3.lcoset(t12, frozenset([t13, c123])) != frozenset([t13, c123])
assert kernel(S3, X) == {e3}
for G in (D4, Q8, S4):
    for K in G.subgroups():
        if G.is_normal(K):
            assert kernel(G, G.coset_gset(K)) == K
done("x.grp.actions.actions-on-cosets.02")

# 03: the computation (ay)^{-1}(ax) = y^{-1}x, on S_3
for a in S3.el:
    for x in S3.el:
        for y in S3.el:
            assert pmul(S3.inv[pmul(a, y)], pmul(a, x)) == pmul(S3.inv[y], x)
print("instance for x.grp.actions.actions-on-cosets.03: the identity (ay)^{-1}(ax) = y^{-1}x in S3")

# 04: transitive actions of D_4
classesD = D4.conj_classes_of_subgroups()
assert len(classesD) == 8
reps = [next(iter(c)) for c in classesD]
degrees = sorted((len(D4) // len(K) for K in reps), reverse=True)
assert degrees == [8, 4, 4, 4, 2, 2, 2, 1]
faithful = sorted((len(D4) // len(K) for K in reps if D4.core(K) == {e4}), reverse=True)
assert faithful == [8, 4, 4]
assert sorted(len(c) for c in classesD) == [1, 1, 1, 1, 1, 1, 2, 2]
assert D4.core(Hs) == {e4} and D4.core(frozenset([e4, rs])) == {e4} and D4.core(Z) == Z
# the list of subgroups and the argument for its completeness
refl = [s, rs, r2s, r3s]
rot = [e4, r, r2, r3]
assert {g for g in D4.el if g != e4 and D4.mul(g, g) == e4} == {r2, *refl}
for i in range(4):
    for j in range(4):
        assert D4.mul(pmul(rot[i], s), pmul(rot[j], s)) == rot[(i - j) % 4]
subs_by_order = {}
for K in D4.subgroups():
    subs_by_order.setdefault(len(K), []).append(K)
assert {k: len(v) for k, v in subs_by_order.items()} == {1: 1, 2: 5, 4: 3, 8: 1}
assert set(subs_by_order[4]) == {D4.sub([r]), frozenset([e4, r2, s, r2s]), frozenset([e4, r2, rs, r3s])}
assert all(r2 in K for K in subs_by_order[4])
# the sides of the square: the stabiliser of the side {1, 2} is <rs>, and D4/<rs> is the action on sides
sides = (frozenset(frozenset([i, (i + 1) % 4]) for i in range(4)), lambda g, e_: frozenset(g[i] for i in e_))
assert rs == cyc(4, [1, 2], [3, 4]) and stab(D4, sides, frozenset([0, 1])) == {e4, rs}
assert len(isomorphisms(D4, D4.coset_gset(frozenset([e4, rs])), sides)) >= 1 and kernel(D4, sides) == {e4}
# brute force: two coset actions are isomorphic exactly when the subgroups are conjugate
subsD = list(D4.subgroups())
for K1 in subsD:
    for K2 in subsD:
        if len(K1) == len(K2) and len(K1) >= 2:
            conj = any(D4.conj(K1, a) == K2 for a in D4.el)
            assert bool(isomorphisms(D4, D4.coset_gset(K1), D4.coset_gset(K2))) == conj
done("x.grp.actions.actions-on-cosets.04")

# 08 (line X, an instance only): <r> and {e, r^2, s, r^2 s} have order 4 and are not isomorphic
assert len(D4.sub([r])) == 4 and any(len(D4.sub([g])) == 4 for g in D4.sub([r]))
assert not any(len(D4.sub([g])) == 4 for g in [e4, r2, s, r2s])
print("instance for x.grp.actions.actions-on-cosets.08: two subgroups of order 4 of D4 that are not isomorphic")

# 05: the flawed step: h a H = a H fails for h = (1 2), a = (1 3) in S_3
assert S3.lcoset(pmul(t12, t13), H) != S3.lcoset(t13, H)
done("x.grp.actions.actions-on-cosets.05")

# 06: (a) a non-injective equivariant map with equal stabilisers
two = disjoint_union(one, one)
f = {p: 0 for p in two[0]}
assert is_equivariant(S3, two, one, f) and all(stab(S3, two, x) == stab(S3, one, 0) for x in two[0])
done("x.grp.actions.actions-on-cosets.06")

# 07: double cosets of <(1 2)> in S_3
dc = {S3.product_set(S3.product_set(H, [g]), H) for g in S3.el}
assert sorted(map(len, dc)) == [2, 4] and 6 % 4 != 0
assert sorted(map(len, orbits(Group(H, pmul), X))) == [1, 2]
done("x.grp.actions.actions-on-cosets.07")

# 09: example hunt
Hrs = frozenset([e4, rs])
X1, X2 = D4.coset_gset(Hs), D4.coset_gset(Hrs)
assert kernel(D4, X1) == kernel(D4, X2) == {e4} and not isomorphisms(D4, X1, X2)
assert len(Xz[0]) == 4 and kernel(D4, Xz) == Z
# rs fixes no corner, s fixes two: the fixed-point counts differ
assert len(fixed(D4, P4, [s])) == 2 and len(fixed(D4, P4, [rs])) == 0
for K in subsQ:
    assert (Q8.core(K) == {qone}) == (len(K) == 1)
done("x.grp.actions.actions-on-cosets.09")

# 10: automorphism groups
assert len(isomorphisms(S3, S3.coset_gset(frozenset([e3])), S3.coset_gset(frozenset([e3])))) == 6
assert len(isomorphisms(S3, P3, P3)) == 1
assert len(isomorphisms(D4, Xz, Xz)) == 4 == len(D4.normaliser(Z)) // len(Z)
autos = isomorphisms(D4, P4, P4)
assert len(autos) == 2 == len(D4.normaliser(Hs)) // len(Hs)
assert {tuple(a[i] for i in range(4)) for a in autos} == {(0, 1, 2, 3), (2, 3, 0, 1)}
assert D4.normaliser(Hs) == {e4, r2, s, r2s}
# (b): a (1 2) a^{-1} = (a(1) a(2)), and the normaliser of <(1 2)> is the stabiliser of 3
for a in S3.el:
    assert pmul(a, t12, S3.inv[a]) == cyc(3, [a[0] + 1, a[1] + 1])
assert S3.normaliser(H) == {g for g in S3.el if g[2] == 2} == H
# (d): corners 1, 3 have stabiliser <s>, corners 2, 4 have <r^2 s>; the normaliser is {a : a(1) in {1, 3}}
assert stab(D4, P4, 0) == stab(D4, P4, 2) == Hs and stab(D4, P4, 1) == stab(D4, P4, 3) == {e4, r2s}
for a in D4.el:
    assert D4.conj(Hs, a) == stab(D4, P4, a[0])
assert D4.normaliser(Hs) == {a for a in D4.el if a[0] in (0, 2)}
assert {a for a in D4.el if a[0] == 0} == {e4, s} and {a for a in D4.el if a[0] == 2} == {r2, r2s}
done("x.grp.actions.actions-on-cosets.10")


# 11: C_p on n points
def cp_actions(p, n):
    # cycle types of elements of order dividing p in S_n, i.e. conjugacy classes of homomorphisms C_p -> S_n
    count = 0
    for k in range(n // p + 1):
        count += 1                    # k cycles of length p, the rest fixed
    return count


for p in (2, 3, 5):
    for n in range(0, 9):
        Sn_types = set()
        # brute force for small n: cycle types of permutations g of n points with g^p = e
        if n <= 7:
            for g in permutations(range(n)):
                h = tuple(range(n))
                for _ in range(p):
                    h = tuple(g[i] for i in h)
                if h == tuple(range(n)):
                    Sn_types.add(cycle_type(g))
            assert len(Sn_types) == n // p + 1 == cp_actions(p, n)
assert 7 // 3 + 1 == 3
done("x.grp.actions.actions-on-cosets.11")

# 12 (c): S_4 = C_4 S_3, and S_3 acts regularly on the six cosets of C_4
C4 = S4.sub([cyc(4, [1, 2, 3, 4])])
assert len(S4.product_set(C4, K3)) == 24 == len(S4.product_set(K3, C4))
Y12 = S4.coset_gset(C4)
S3in4 = Group(K3, pmul)
assert len(Y12[0]) == 6 and len(orbits(S3in4, Y12)) == 1
assert all(len(stab(S3in4, Y12, C)) == 1 for C in Y12[0])
done("x.grp.actions.actions-on-cosets.12")

# 13: fibres of an equivariant map G/H -> G/K, on S_4 and D_4
for G in (S4, D4):
    subs = list(G.subgroups())
    for K1 in subs:
        for K2 in subs:
            n1, n2 = len(G) // len(K1), len(G) // len(K2)
            maps = equivariant_maps(G, G.coset_gset(K1), G.coset_gset(K2)) if n2 ** n1 <= 5000 else None
            exists = any(K1 <= G.conj(K2, a) for a in G.el)
            if maps is not None:
                assert bool(maps) == exists
                assert len(maps) == len(fixed(G, G.coset_gset(K2), K1))
                for fm in maps:
                    sizes_f = {}
                    for x, y in fm.items():
                        sizes_f[y] = sizes_f.get(y, 0) + 1
                    assert len(sizes_f) == len(G) // len(K2)
                    assert set(sizes_f.values()) == {len(K2) // len(K1)}
print("instances of grp.actions.maps-between-coset-spaces and of Exercise 13: every pair of subgroups of S4 and D4 with at most 5000 maps between the coset sets")

# 14: subgroups H of S_4 with S_4 = H S_3
trans = [K for K in S4.subgroups() if len(S4.product_set(K, K3)) == 24]
assert len(trans) == 9
assert all(len(orbits(Group(K, pmul), P4)) == 1 for K in trans)
assert sorted(len(K) for K in trans) == [4, 4, 4, 4, 8, 8, 8, 12, 24]
assert sum(1 for K in trans if len(K) == 4 and all(cycle_type(g) in ((1, 1, 1, 1), (2, 2)) for g in K)) == 1
assert sum(1 for K in S4.subgroups() if len(K) == 4) == 7
done("x.grp.actions.actions-on-cosets.14")

# 15: actions of S_3 on 3 and on 6 points, up to isomorphism
a_, b_ = t12, c123


def count_actions(n):
    """Conjugacy classes of homomorphisms S_3 -> S_n, given by the images of (1 2) and (1 2 3)."""
    Sn = list(permutations(range(n)))
    idn = tuple(range(n))
    invo = [x for x in Sn if pmul(x, x) == idn]
    order3 = [y for y in Sn if pmul(y, y, y) == idn]
    homs = set()
    for x in invo:
        for y in order3:
            if pmul(x, y, x, y) == idn:     # (xy)^2 = e, the relation of S_3 with x^2 = y^3 = e
                homs.add((x, y))
    classes_, seen = 0, set()
    for hm in homs:
        if hm in seen:
            continue
        classes_ += 1
        for g in Sn:
            gi = tuple(sorted(range(n), key=lambda i: g[i]))
            seen.add((pmul(g, hm[0], gi), pmul(g, hm[1], gi)))
    return classes_


assert pmul(a_, b_, a_, b_) == e3
assert count_actions(3) == 3
assert count_actions(6) == 8
sols6 = [(a1, b1, c1, d1) for a1 in range(2) for b1 in range(3) for c1 in range(4) for d1 in range(7)
         if 6 * a1 + 3 * b1 + 2 * c1 + d1 == 6]
assert len(sols6) == 8
assert len([1 for a1 in range(1) for b1 in range(2) for c1 in range(2) for d1 in range(4)
            if 6 * a1 + 3 * b1 + 2 * c1 + d1 == 3]) == 3
done("x.grp.actions.actions-on-cosets.15")

# 16: twisting V_4 by the automorphism exchanging a and b
alpha = {(0, 0): (0, 0), va: vb, vb: va, vc: vc}
Xa = V4.coset_gset(Va)
tw = (Xa[0], lambda g, x: Xa[1](alpha[g], x))
assert is_action(V4, tw)
assert kernel(V4, tw) == Vb and kernel(V4, Xa) == Va
assert isomorphisms(V4, tw, V4.coset_gset(Vb))
done("x.grp.actions.actions-on-cosets.16")

# 17: orbits of G on G/H x G/K and double cosets
for G, H1, K1 in [(S3, H, H), (D4, Hs, Hs), (D4, Hs, Hrs), (S4, K3, K3), (A4, frozenset([e4]), A4.sub([cyc(4, [1, 2, 3])]))]:
    Y1, Y2 = G.coset_gset(H1), G.coset_gset(K1)
    pairs = (frozenset(product(Y1[0], Y2[0])), lambda g, p: (Y1[1](g, p[0]), Y2[1](g, p[1])))
    dcs = {G.product_set(G.product_set(H1, [g]), K1) for g in G.el}
    assert len(orbits(G, pairs)) == len(dcs)
assert sorted(map(len, orbits(S3, (frozenset(product(X[0], X[0])), lambda g, p: (S3.lcoset(g, p[0]), S3.lcoset(g, p[1])))))) == [3, 6]
done("x.grp.actions.actions-on-cosets.17")

# 18: the table of marks of S_3, and two actions with equal fixed-point counts
C2s, C3s = H, A3
order = [frozenset([e3]), C2s, C3s, S3.el]
marks = [[len(fixed(S3, S3.coset_gset(K), Hh)) for K in order] for Hh in order]
assert marks == [[6, 3, 2, 1], [0, 1, 0, 1], [0, 0, 2, 1], [0, 0, 0, 1]]
for i, Hh in enumerate(order):
    for j, K in enumerate(order):
        assert (marks[i][j] != 0) == any(Hh <= S3.conj(K, a) for a in S3.el)
        if i == j:
            assert marks[i][j] == len(S3.normaliser(K)) // len(K)
X18 = disjoint_union(S3.coset_gset(C2s), S3.coset_gset(C2s), S3.coset_gset(C3s))
Y18 = disjoint_union(S3.coset_gset(frozenset([e3])), S3.coset_gset(S3.el), S3.coset_gset(S3.el))
assert len(X18[0]) == len(Y18[0]) == 8
for g in S3.el:
    assert len(fixed(S3, X18, [g])) == len(fixed(S3, Y18, [g]))
assert [len(fixed(S3, X18, [g])) for g in (e3, t12, c123)] == [8, 2, 2]
assert len(fixed(S3, X18, S3.el)) == 0 and len(fixed(S3, Y18, S3.el)) == 2
done("x.grp.actions.actions-on-cosets.18")

# 19: for cyclic groups of order up to 6, actions on up to 6 points are determined by fixed-point counts
for m in range(1, 7):
    Cm = Group(range(m), lambda a, b: (a + b) % m)
    subs = sorted(Cm.subgroups(), key=len)
    for npts in range(0, 7):
        # an action up to isomorphism: how many orbits of each type C_m / D (D a subgroup)
        seen = {}
        def build(i, left, counts):
            if i == len(subs):
                if left == 0:
                    yield tuple(counts)
                return
            size = m // len(subs[i])
            for k in range(left // size + 1):
                yield from build(i + 1, left - k * size, counts + [k])
        for counts in build(0, npts, []):
            prof = tuple(sum(c * (m // len(D) if all(g in D for g in Cm.sub([x])) else 0)
                             for c, D in zip(counts, subs)) for x in range(m))
            assert prof not in seen, (m, npts)
            seen[prof] = counts
print("instances for x.grp.actions.actions-on-cosets.19: cyclic groups of order at most 6 on at most 6 points")
