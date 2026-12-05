"""Checks of the concrete claims in 04-homs-and-automorphisms-of-products.md.

Run from the cluster directory: python3 checks/homs_and_automorphisms.py
Plain Python; no packages needed. Groups are finite sets of hashable elements with a
multiplication; homomorphisms are found by choosing images of generators and extending
along the Cayley graph. Permutations are tuples on 0..n-1 (points are numbered from 0 here,
from 1 in the lesson) and compose right to left, as in the lesson: (s t)(i) = s(t(i)).
"""
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


class Group:
    def __init__(self, elements, mul, e, gens):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        self.gens = list(gens)
        assert self.closure(self.gens) == set(self.elements), "generators do not generate"

    def __len__(self):
        return len(self.elements)

    def closure(self, gens):
        seen, todo = {self.e}, [self.e]
        while todo:
            x = todo.pop()
            for s in gens:
                y = self.mul(x, s)
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return seen

    def power(self, x, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def inv(self, x):
        return self.power(x, self.order(x) - 1)

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elements for y in self.elements)

    def centre(self):
        return {z for z in self.elements if all(self.mul(z, x) == self.mul(x, z) for x in self.elements)}


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0, [1 % n] if n > 1 else [])


def prod(G, H):
    els = [(g, h) for g in G.elements for h in H.elements]
    gens = [(g, H.e) for g in G.gens] + [(G.e, h) for h in H.gens]
    return Group(els, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e), gens)


def pmul(s, t):  # right to left: apply t first
    return tuple(s[t[i]] for i in range(len(t)))


def perm_group(gens, n):
    e = tuple(range(n))
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for s in gens:
            y = pmul(x, s)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return Group(seen, pmul, e, gens)


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return tuple(p)


S3 = perm_group([cyc(3, (0, 1)), cyc(3, (0, 1, 2))], 3)
D4 = perm_group([cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))], 4)
S4 = perm_group([cyc(4, (0, 1)), cyc(4, (0, 1, 2, 3))], 4)

# Q_8 as pairs (sign, unit) with unit in '1ijk'
QT = {('1', x): (1, x) for x in '1ijk'}
QT.update({(x, '1'): (1, x) for x in '1ijk'})
QT.update({('i', 'i'): (-1, '1'), ('j', 'j'): (-1, '1'), ('k', 'k'): (-1, '1'),
           ('i', 'j'): (1, 'k'), ('j', 'i'): (-1, 'k'), ('j', 'k'): (1, 'i'),
           ('k', 'j'): (-1, 'i'), ('k', 'i'): (1, 'j'), ('i', 'k'): (-1, 'j')})


def qmul(a, b):
    s, u = QT[(a[1], b[1])]
    return (a[0] * b[0] * s, u)


Q8 = Group([(s, u) for s in (1, -1) for u in '1ijk'], qmul, (1, '1'), [(1, 'i'), (1, 'j')])
V4 = prod(cyclic(2), cyclic(2))
C = {n: cyclic(n) for n in range(1, 13)}
TRIV = cyclic(1)
SGN = {g: (0 if sum(1 for i in range(3) for j in range(i + 1, 3) if g[i] > g[j]) % 2 == 0 else 1)
       for g in S3.elements}


def homs(G, H, injective=False):
    """All homomorphisms G -> H, as dicts."""
    out = []
    for imgs in product(H.elements, repeat=len(G.gens)):
        f, todo, ok = {G.e: H.e}, [G.e], True
        while todo and ok:
            x = todo.pop()
            for s, t in zip(G.gens, imgs):
                y, v = G.mul(x, s), H.mul(f[x], t)
                if y in f:
                    if f[y] != v:
                        ok = False
                        break
                else:
                    f[y] = v
                    todo.append(y)
        if ok:
            if not injective or len(set(f.values())) == len(G):
                out.append(f)
    return out


def auts(G):
    return [f for f in homs(G, G) if len(set(f.values())) == len(G)]


def key(f, G):
    return tuple(f[x] for x in G.elements)


def aut_group(G):
    """Aut(G) as a Group under composition (f g)(x) = f(g(x))."""
    A = [key(f, G) for f in auts(G)]
    idx = {x: i for i, x in enumerate(G.elements)}

    def comp(f, g):
        return tuple(f[idx[g[i]]] for i in range(len(G)))
    ident = tuple(G.elements)
    return Group(A, comp, ident, A)


def order_profile(G):
    prof = {}
    for x in G.elements:
        k = G.order(x)
        prof[k] = prof.get(k, 0) + 1
    return prof


def is_hom_on_all(G, H, f):
    return all(f[G.mul(x, y)] == H.mul(f[x], f[y]) for x in G.elements for y in G.elements)


# --- grp.products.pair-klein-and-c2-c3 -------------------------------------------------
K = prod(C[2], C[2])
AK = auts(K)
assert len(AK) == 6
e1, e2 = (1, 0), (0, 1)
mats = set()
for f in AK:
    a, b = f[e1], f[e2]           # columns: images of e1 and e2
    mats.add(((a[0], b[0]), (a[1], b[1])))
listed = {((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 1), (0, 1)), ((1, 0), (1, 1)),
          ((0, 1), (1, 1)), ((1, 1), (1, 0))}
assert mats == listed
# the invertible 2 by 2 matrices over F_2 are exactly these six
inv = {((a, b), (c, d)) for a, b, c, d in product(range(2), repeat=4) if (a * d - b * c) % 2 == 1}
assert inv == listed
# only the identity carries both C_2 x 0 and 0 x C_2 into themselves
both = [f for f in AK if f[e1][1] == 0 and f[e2][0] == 0]
assert len(both) == 1
C23 = prod(C[2], C[3])
A23 = auts(C23)
assert len(A23) == 2
for f in A23:
    assert f[(1, 0)] == (1, 0) and f[(0, 1)] in [(0, 1), (0, 2)]
assert len(homs(C[2], C[3])) == 1 and len(homs(C[3], C[2])) == 1
done("grp.products.pair-klein-and-c2-c3")

# --- grp.products.homs-out-of-product (instances of the correspondence) ---------------------
for G, H, Kt in [(C[2], C[2], S3), (C[2], C[3], S3), (C[2], C[2], D4), (C[3], C[2], C[6]), (C[2], C[2], Q8)]:
    P = prod(G, H)
    n_pairs = sum(1 for a in homs(G, Kt) for b in homs(H, Kt)
                  if all(Kt.mul(a[g], b[h]) == Kt.mul(b[h], a[g]) for g in G.elements for h in H.elements))
    assert len(homs(P, Kt)) == n_pairs
done("grp.products.homs-out-of-product (instances)")

# --- grp.products.false-homs-out-are-pairs -------------------------------------------------
t12, t13 = cyc(3, (0, 1)), cyc(3, (0, 2))
alpha = {0: S3.e, 1: t12}
beta = {0: S3.e, 1: t13}
phi = {(x, y): pmul(alpha[x], beta[y]) for x in range(2) for y in range(2)}
assert pmul(t12, t13) == cyc(3, (0, 2, 1))          # (1 2)(1 3) = (1 3 2)
assert S3.order(phi[(1, 1)]) == 3
assert not is_hom_on_all(K, S3, phi)
assert pmul(t12, t13) != pmul(t13, t12)
assert pmul(t13, t12) == cyc(3, (0, 1, 2))          # (1 3)(1 2) = (1 2 3)
done("grp.products.false-homs-out-are-pairs")

# --- grp.products.eg-aut-of-klein --------------------------------------------------------
nz = [(1, 0), (0, 1), (1, 1)]
perms_induced = {tuple(f[x] for x in nz) for f in AK}
assert len(perms_induced) == 6 and all(sorted(p) == sorted(nz) for p in perms_induced)
AutK = aut_group(K)
assert not AutK.is_abelian() and len(AutK) == 6
done("grp.products.eg-aut-of-klein")

# --- grp.products.eg-aut-of-c4-times-c2 and Exercises 3, 4, 5 -----------------------------------
C42 = prod(C[4], C[2])
a, b = (1, 0), (0, 1)
A42 = auts(C42)
assert len(A42) == 8
assert len(homs(C42, C42)) == 32   # all endomorphisms: 4 * 2 * 2 * 2
images = {(f[a], f[b]) for f in A42}
assert images == {((u, c), (beta_, 1)) for u in (1, 3) for c in (0, 1) for beta_ in (0, 2)}
AutC42 = aut_group(C42)
assert not AutC42.is_abelian()
assert order_profile(AutC42) == {1: 1, 2: 5, 4: 2}     # five elements of order 2: D_4, not Q_8
assert order_profile(D4) == {1: 1, 2: 5, 4: 2} and order_profile(Q8) == {1: 1, 2: 1, 4: 6}
# the five elements of order 2, as (u, beta(1), gamma(1)) with (s, t) -> (u s + beta(1) t, gamma(1) s + t)
def aut_from(u, bb, gg):
    return {(s_, t): ((u * s_ + bb * t) % 4, (gg * s_ + t) % 2) for s_ in range(4) for t in range(2)}
assert {key(f, C42) for f in A42} == {key(aut_from(u, bb, gg), C42) for u in (1, 3) for bb in (0, 2) for gg in (0, 1)}
invols = sorted((u, bb, gg) for u in (1, 3) for bb in (0, 2) for gg in (0, 1)
                if (u, bb, gg) != (1, 0, 0) and all(aut_from(u, bb, gg)[aut_from(u, bb, gg)[z]] == z for z in C42.elements))
assert invols == [(1, 0, 1), (1, 2, 0), (3, 0, 0), (3, 0, 1), (3, 2, 0)]
done("grp.products.eg-aut-of-c4-times-c2")
# Exercise 3: automorphisms fixing C_4 x 1 pointwise
fix = [f for f in A42 if f[a] == a]
assert len(fix) == 2
assert {f[b] for f in fix} == {(0, 1), (2, 1)}
moved = [f for f in fix if {f[x] for x in [(0, 0), (0, 1)]} != {(0, 0), (0, 1)}]
assert len(moved) == 1 and moved[0][b] == (2, 1)
done("x.grp.products.homs-and-automorphisms-of-products.03")
# Exercise 4: elements of order 4 and of order 2, and the count 4 x 2
o4 = [x for x in C42.elements if C42.order(x) == 4]
o2 = [x for x in C42.elements if C42.order(x) == 2]
assert sorted(o4) == [(1, 0), (1, 1), (3, 0), (3, 1)] and sorted(o2) == [(0, 1), (2, 0), (2, 1)]
for x in o4:
    assert C42.power(x, 2) == (2, 0)
    ok = [y for y in o2 if y not in C42.closure([x])]
    assert sorted(ok) == [(0, 1), (2, 1)]
# the three automorphisms named in the solution: psi of order 2, chi of order 2, psi mu != mu psi
psi4 = {(s_, t): ((s_ + 2 * t) % 4, t) for s_ in range(4) for t in range(2)}
chi4 = {(s_, t): ((-s_) % 4, t) for s_ in range(4) for t in range(2)}
mu4 = {(s_, t): (s_, (s_ + t) % 2) for s_ in range(4) for t in range(2)}
for m_ in (psi4, chi4, mu4):
    assert is_hom_on_all(C42, C42, m_) and len(set(m_.values())) == 8
assert psi4 != chi4 and all(psi4[psi4[z]] == z for z in C42.elements) and all(chi4[chi4[z]] == z for z in C42.elements)
assert psi4[mu4[a]] == (3, 1) and mu4[psi4[a]] == (1, 1)
# grp.products.eg-aut-of-c4-times-c2 names psi, mu, chi as (1, 2, 0), (1, 0, 1), (3, 0, 0)
assert aut_from(1, 2, 0) == psi4 and aut_from(1, 0, 1) == mu4 and aut_from(3, 0, 0) == chi4
assert order_profile(Q8)[2] == 1
done("x.grp.products.homs-and-automorphisms-of-products.04")
# Exercise 5: the flawed count gives 12; the 4 extra maps are homomorphisms that are not onto
cand = [(x, y) for x in o4 for y in o2]
assert len(cand) == 12
hom_cand = []
for x, y in cand:
    f = {(i, j): C42.mul(C42.power(x, i), C42.power(y, j)) for i in range(4) for j in range(2)}
    assert is_hom_on_all(C42, C42, f)
    hom_cand.append(f)
bad = [f for f in hom_cand if len(set(f.values())) < 8]
assert len(bad) == 4 and all(f[b] == (2, 0) for f in bad) and all(len(set(f.values())) == 4 for f in bad)
done("x.grp.products.homs-and-automorphisms-of-products.05")

# --- grp.products.eg-aut-of-s3-times-c2 ------------------------------------------------------
S3C2 = prod(S3, C[2])
AS = auts(S3C2)
assert len(AS) == 12
AutS = aut_group(S3C2)
# Aut is S_3 x C_2: non-abelian, centre of order 2, and S_3 x C_2 has this order profile
assert not AutS.is_abelian() and len(AutS.centre()) == 2
assert order_profile(AutS) == order_profile(S3C2) == {1: 1, 2: 7, 3: 2, 6: 2}
psi = {(g, c): (g, (c + SGN[g]) % 2) for g in S3.elements for c in range(2)}
# the odd permutations of S_3 are exactly its elements of order 2
assert {g for g in S3.elements if SGN[g] == 1} == {g for g in S3.elements if S3.order(g) == 2}
assert is_hom_on_all(S3C2, S3C2, psi) and len(set(psi.values())) == 12
# psi carries S_3 x 1 onto the graph of the sign, and commutes with every alpha x 1
graph = {(g, SGN[g]) for g in S3.elements}
assert {psi[(g, 0)] for g in S3.elements} == graph
assert graph != {(g, 0) for g in S3.elements}
for f in auts(S3):
    assert all(SGN[f[g]] == SGN[g] for g in S3.elements)        # automorphisms of S_3 keep the sign
    ax1 = {(g, c): (f[g], c) for g in S3.elements for c in range(2)}
    assert all(psi[ax1[x]] == ax1[psi[x]] for x in S3C2.elements)
# exactly two subgroups isomorphic to S_3 (non-abelian of order 6)
subs6 = set()
for x in S3C2.elements:
    for y in S3C2.elements:
        Hs = frozenset(S3C2.closure([x, y]))
        if len(Hs) == 6 and any(S3C2.mul(p, q) != S3C2.mul(q, p) for p in Hs for q in Hs):
            subs6.add(Hs)
assert subs6 == {frozenset((g, 0) for g in S3.elements), frozenset(graph)}
# Hom(S_3, C_2) has two elements and Hom(C_2, Z(S_3)) is trivial
assert len(homs(S3, C[2])) == 2 and S3.centre() == {S3.e}
done("grp.products.eg-aut-of-s3-times-c2")

# --- grp.products.eg-gl-small and Exercise 1 ------------------------------------------------------
def gl_order(n, p):
    out = 1
    for k in range(n):
        out *= p ** n - p ** k
    return out


C33 = prod(C[3], C[3])
assert len(auts(C33)) == 48 == gl_order(2, 3)
C222 = prod(prod(C[2], C[2]), C[2])
assert len(auts(C222)) == 168 == gl_order(3, 2)
done("grp.products.eg-gl-small")
assert [gl_order(2, 2), gl_order(2, 3), gl_order(3, 2), gl_order(2, 5)] == [6, 48, 168, 480]


def gl_count(n, p):
    return sum(1 for m in product(range(p), repeat=n * n) if det_mod(m, n, p) != 0)


def det_mod(m, n, p):
    if n == 2:
        return (m[0] * m[3] - m[1] * m[2]) % p
    a = [m[0:3], m[3:6], m[6:9]]
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])) % p


assert [gl_count(2, 2), gl_count(2, 3), gl_count(3, 2), gl_count(2, 5)] == [6, 48, 168, 480]
# GL_2(F_2) acts faithfully on the three non-zero vectors: 6 distinct permutations
acts = set()
for m in product(range(2), repeat=4):
    if det_mod(m, 2, 2):
        acts.add(tuple(((m[0] * v[0] + m[1] * v[1]) % 2, (m[2] * v[0] + m[3] * v[1]) % 2) for v in nz))
assert len(acts) == 6
done("x.grp.products.homs-and-automorphisms-of-products.01")

# --- grp.products.eg-hom-counts-of-cyclic-products (instances; the example also proves the formula) ---
for m, n, k in product(range(1, 7), range(1, 7), range(1, 9)):
    if m <= 6 and n <= 6 and k <= 8 and (m * n <= 24):
        Cm = cyclic(m)
        Cn = cyclic(n)
        Ck = cyclic(k)
        assert len(homs(prod(Cm, Cn), Ck)) == gcd(m, k) * gcd(n, k)
assert len(homs(prod(C[4], C[6]), C[8])) == 8
# into S_3 the count can be smaller than the product (C_2 x C_2: 10 < 16) or equal to it (C_3 x C_3: 9)
assert len(homs(V4, S3)) == 10 and len(homs(C[2], S3)) ** 2 == 16
assert len(homs(prod(C[3], C[3]), S3)) == 9 == len(homs(C[3], S3)) ** 2
done("grp.products.eg-hom-counts-of-cyclic-products (instances m, n <= 6, k <= 8)")

# --- grp.products.eg-permutations-not-automorphisms ----------------------------------------
# every permutation of C_2 x C_2 fixing 0 is an automorphism; in C_3 x C_3 only 48 of 8! are
assert all(any(all(f[x] == p[i] for i, x in enumerate(nz)) for f in AK) for p in permutations(nz))
tau = {x: x for x in C33.elements}
tau[(1, 0)], tau[(2, 0)] = (2, 0), (1, 0)
assert not is_hom_on_all(C33, C33, tau)
assert C33.mul((1, 0), (0, 1)) == (1, 1) and tau[(1, 1)] == (1, 1) and C33.mul(tau[(1, 0)], tau[(0, 1)]) == (2, 1)
assert 40320 == len(list(permutations(range(8))))
done("grp.products.eg-permutations-not-automorphisms")

# --- grp.products.false-automorphisms-preserve-factors ----------------------------------------
swap = {(x, y): (y, x) for x in range(2) for y in range(2)}
assert is_hom_on_all(K, K, swap) and {swap[(x, 0)] for x in range(2)} == {(0, 0), (0, 1)}
done("grp.products.false-automorphisms-preserve-factors (swap; psi checked above)")

# --- grp.products.false-centreless-product-aut and Exercise 8 ----------------------------------
S3S3 = prod(S3, S3)
# a generating pair, to keep the search small
g1, g2 = (cyc(3, (0, 1)), cyc(3, (0, 1, 2))), (cyc(3, (0, 1, 2)), cyc(3, (0, 1)))
S3S3.gens = [g1, g2]
assert S3S3.closure(S3S3.gens) == set(S3S3.elements)
AS3S3 = auts(S3S3)
assert len(AS3S3) == 72 and len(auts(S3)) == 6 and 72 == 2 * 6 * 6
assert S3.centre() == {S3.e}
done("grp.products.false-centreless-product-aut")
# the only normal subgroups of S_3 x S_3 isomorphic to S_3 are the two factors
def normal(G, Hs):
    return all(G.mul(G.mul(g, h), G.inv(g)) in Hs for g in G.elements for h in Hs)


norm6 = set()
for x in S3S3.elements:
    for y in S3S3.elements:
        Hs = frozenset(S3S3.closure([x, y]))
        if len(Hs) == 6 and any(S3S3.mul(p, q) != S3S3.mul(q, p) for p in Hs for q in Hs) and normal(S3S3, Hs):
            norm6.add(Hs)
f1 = frozenset((g, S3.e) for g in S3.elements)
f2 = frozenset((S3.e, g) for g in S3.elements)
assert norm6 == {f1, f2}
# automorphisms keeping both factors: 36; the swap is not one of them
keep = [f for f in AS3S3 if {f[x] for x in f1} == f1 and {f[x] for x in f2} == f2]
assert len(keep) == 36
done("x.grp.products.homs-and-automorphisms-of-products.08")

# --- Exercise 2 --------------------------------------------------------------------------------
H1 = homs(prod(C[4], C[2]), C[4])
assert len(H1) == 8
assert {(f[(1, 0)], f[(0, 1)]) for f in H1} == {(u, v) for u in range(4) for v in (0, 2)}
assert len(homs(prod(S3, C[2]), C[2])) == 4
H3 = homs(V4, S3)
assert len(H3) == 10
assert sum(1 for f in H3 if len(set(f.values())) == 2) == 9   # 3 transpositions x 3 non-trivial maps V_4 -> C_2
assert sum(1 for f in H3 if len(set(f.values())) == 1) == 1
done("x.grp.products.homs-and-automorphisms-of-products.02")

# --- Exercise 6 ----------------------------------------------------------------------------------
A30 = aut_group(prod(prod(C[2], C[3]), C[5]))
assert len(A30) == 8 and A30.is_abelian() and order_profile(A30) == {1: 1, 2: 3, 4: 4}  # C_2 x C_4
A62 = aut_group(prod(C[6], C[2]))
assert len(A62) == 12 and not A62.is_abelian() and order_profile(A62) == order_profile(S3C2)
assert len(A62.centre()) == 2
A125 = aut_group(prod(C[12], C[5]))
assert len(A125) == 16 and A125.is_abelian() and order_profile(A125) == {1: 1, 2: 7, 4: 8}  # C_2 x C_2 x C_4
units60 = [u for u in range(60) if gcd(u, 60) == 1]
assert len(units60) == 16
done("x.grp.products.homs-and-automorphisms-of-products.06")

# --- Exercise 7 --------------------------------------------------------------------------------
assert len(auts(C[2])) == 1 and not AutK.is_abelian()
done("x.grp.products.homs-and-automorphisms-of-products.07")

# --- Exercise 12 (instances): C_2 x C_4, C_3 x C_9, C_4 x C_4 -------------------------------------
for p in (2, 3):
    G = prod(cyclic(p), cyclic(p * p))
    assert len(auts(G)) == p ** 3 * (p - 1) ** 2
    els = G.elements
    assert sum(1 for x in els if G.order(x) == p * p) == p ** 3 - p ** 2
    assert sum(1 for x in els if G.power(x, p) == G.e) == p * p
assert len(auts(prod(C[4], C[4]))) == 96
done("x.grp.products.homs-and-automorphisms-of-products.12 (p = 2, 3 and C_4 x C_4)")

# --- Exercise 15 (instances): Aut(C_m x C_n) abelian iff gcd(m, n) = 1, for 1 <= m <= n <= 8 ------
for m in range(1, 9):
    for n in range(m, 9):
        if m * n <= 40:
            Ag = aut_group(prod(cyclic(m), cyclic(n)))
            assert Ag.is_abelian() == (gcd(m, n) == 1), (m, n)
# the two automorphisms of C_2 x C_4 named in the solution do not commute
# x = [[1, r],[0, 1]] with r : C_4 -> C_2 reduction, y = [[1, 0],[i, 1]] with i : C_2 -> C_4, 1 -> 2
X = {(s, t): (s, (t + s) % 2) for s in range(4) for t in range(2)}      # on C_4 x C_2: (s, t) -> (s, t + r(s))
Y = {(s, t): ((s + 2 * t) % 4, t) for s in range(4) for t in range(2)}  # (s, t) -> (s + i(t), t)
assert is_hom_on_all(C42, C42, X) and is_hom_on_all(C42, C42, Y)
assert any(X[Y[z]] != Y[X[z]] for z in C42.elements)
done("x.grp.products.homs-and-automorphisms-of-products.15 (instances)")

# --- Exercise 16: GL_2(F_3) on the four lines of F_3^2 --------------------------------------
vecs = [v for v in product(range(3), repeat=2) if v != (0, 0)]
lines = sorted({frozenset([v, ((2 * v[0]) % 3, (2 * v[1]) % 3)]) for v in vecs}, key=sorted)
assert len(lines) == 4
GL23 = [m for m in product(range(3), repeat=4) if det_mod(m, 2, 3)]
assert len(GL23) == 48


def apply(m, v):
    return ((m[0] * v[0] + m[1] * v[1]) % 3, (m[2] * v[0] + m[3] * v[1]) % 3)


images = set()
kernel = []
for m in GL23:
    perm_ = tuple(lines.index(frozenset(apply(m, v) for v in L)) for L in lines)
    images.add(perm_)
    if perm_ == (0, 1, 2, 3):
        kernel.append(m)
assert sorted(kernel) == sorted([(1, 0, 0, 1), (2, 0, 0, 2)])
assert len(images) == 24
done("x.grp.products.homs-and-automorphisms-of-products.16")

# --- Exercise 17: homomorphisms into D_4 and Q_8 -------------------------------------------------
table = {}
for name, Tgt in (("D4", D4), ("Q8", Q8)):
    for sname, Src in (("C2", C[2]), ("C4", C[4]), ("V4", V4)):
        table[(sname, name)] = (len(homs(Src, Tgt)), len(homs(Src, Tgt, injective=True)))
assert table == {("C2", "D4"): (6, 5), ("C4", "D4"): (8, 2), ("V4", "D4"): (28, 12),
                 ("C2", "Q8"): (2, 1), ("C4", "Q8"): (8, 6), ("V4", "Q8"): (4, 0)}
done("x.grp.products.homs-and-automorphisms-of-products.17")

# --- Exercise 21: C_6 x C_6 = (C_2 x C_2) x (C_3 x C_3) -------------------------------------------
C66 = prod(C[6], C[6])
other = prod(prod(C[2], C[2]), prod(C[3], C[3]))
iso = {(x, y): ((x % 2, y % 2), (x % 3, y % 3)) for x in range(6) for y in range(6)}
assert len(set(iso.values())) == 36 and is_hom_on_all(C66, other, iso)
assert order_profile(C[6]) != order_profile(V4) and order_profile(C[6]) != order_profile(C33)
done("x.grp.products.homs-and-automorphisms-of-products.21")

# --- grp.products.hom-counts-determine-group: the sorting by kernel, on instances ---------------
def normal_subgroups(G):
    subs = set()
    for x in G.elements:
        for y in G.elements:
            Hs = frozenset(G.closure([x, y]))
            if normal(G, Hs):
                subs.add(Hs)
    return subs


for L, T in [(C[4], D4), (V4, D4), (S3, S3C2), (D4, Q8), (C[6], S3C2)]:
    total = len(homs(L, T))
    by_kernel = {}
    for f in homs(L, T):
        kern = frozenset(x for x in L.elements if f[x] == T.e)
        by_kernel[kern] = by_kernel.get(kern, 0) + 1
    assert set(by_kernel) <= normal_subgroups(L)
    assert sum(by_kernel.values()) == total
done("grp.products.hom-counts-determine-group (sorting by kernel, instances)")

# --- grp.products.cancellation: the product rule for counts, on instances -------------------------
for L in (C[2], C[3], C[4], V4, S3):
    for A_, G_ in ((S3, C[2]), (C[4], C[2]), (D4, C[3]), (Q8, V4)):
        assert len(homs(L, prod(A_, G_))) == len(homs(L, A_)) * len(homs(L, G_))
done("grp.products.cancellation (product rule for counts, instances)")

# --- grp.products.aut-of-power: the order |Aut(G)|^n n! for G = S_3, n = 2; the case C_2, n = 2 ----
assert len(AS3S3) == len(auts(S3)) ** 2 * 2
assert len(auts(C[2])) ** 2 * 2 == 2 and len(AK) == 6
# indecomposability cannot be dropped in part 3: G = S_3 x S_3, n = 2
assert len(AS3S3) ** 2 * 2 == 10368 and len(auts(S3)) ** 4 * 24 == 31104
assert S3S3.centre() == {S3S3.e}
done("grp.products.aut-of-power (instances)")
