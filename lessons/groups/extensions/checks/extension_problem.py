"""Checks of the concrete claims in 01-extension-problem.md.

Run from the cluster directory: python3 checks/extension_problem.py
Plain Python; no sympy needed. Every group is a multiplication table on 0..n-1 with identity 0.

An extension of N by Q with middle group G is a pair (i, pi): i an injective homomorphism N -> G,
pi a surjective homomorphism G -> Q, with image of i equal to kernel of pi. Two such pairs on the
same G are equivalent when some automorphism theta of G has theta.i = i' and pi'.theta = pi. Every
extension whose middle group is isomorphic to G is equivalent to one on G itself, so the classes of
extensions of N by Q are counted by listing the groups G of order |N||Q| and, on each, the orbits of
Aut(G) on the pairs (i, pi). This count uses nothing from the lesson's theorems; it is compared with
them afterwards.
"""
from itertools import permutations, product


# ---------------------------------------------------------------------------- groups as tables

class Grp:
    def __init__(self, name, elements, op):
        """elements: list with the identity first; op(a, b) the product of a and b."""
        self.name = name
        self.elts = list(elements)
        index = {x: k for k, x in enumerate(self.elts)}
        assert len(index) == len(self.elts)
        self.n = len(self.elts)
        self.mul = [[index[op(a, b)] for b in self.elts] for a in self.elts]
        self.inv = [next(y for y in range(self.n) if self.mul[x][y] == 0) for x in range(self.n)]
        self.index = index
        for x in range(self.n):
            assert self.mul[0][x] == x == self.mul[x][0]
        for a in range(self.n):  # associativity
            for b in range(self.n):
                ab = self.mul[a][b]
                for c in range(self.n):
                    assert self.mul[ab][c] == self.mul[a][self.mul[b][c]]

    def el(self, x):
        return self.index[x]

    def order(self, x):
        k, y = 1, x
        while y != 0:
            y, k = self.mul[y][x], k + 1
        return k

    def power(self, x, k):
        y = 0
        for _ in range(k):
            y = self.mul[y][x]
        return y

    def conj(self, g, x):
        return self.mul[self.mul[g][x]][self.inv[g]]

    def is_abelian(self):
        return all(self.mul[a][b] == self.mul[b][a] for a in range(self.n) for b in range(self.n))

    def centre(self):
        return [z for z in range(self.n) if all(self.mul[z][g] == self.mul[g][z] for g in range(self.n))]

    def signature(self):
        """An invariant that tells apart the groups of each order used here (asserted below)."""
        return (self.n, tuple(sorted(self.order(x) for x in range(self.n))), self.is_abelian(), len(self.centre()))

    def closure(self, gens):
        seen, todo = {0}, [0]
        while todo:
            x = todo.pop()
            for g in gens:
                y = self.mul[x][g]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    def generators(self):
        gens, span = [], frozenset([0])
        for x in sorted(range(self.n), key=lambda x: -self.order(x)):
            if x not in span:
                gens.append(x)
                span = self.closure(gens)
        return gens

    def subgroups(self):
        subs = {frozenset([0])}
        frontier = list(subs)
        while frontier:
            new = []
            for H in frontier:
                for x in range(self.n):
                    if x not in H:
                        K = self.closure(list(H) + [x])
                        if K not in subs:
                            subs.add(K)
                            new.append(K)
            frontier = new
        return subs

    def normal_subgroups(self):
        return [H for H in self.subgroups()
                if all(self.conj(g, h) in H for g in range(self.n) for h in H)]


def cyclic(n):
    return Grp(f"C{n}", range(n), lambda a, b: (a + b) % n)


def direct(G, H, name=None):
    elts = [(a, b) for a in range(G.n) for b in range(H.n)]
    return Grp(name or f"{G.name}x{H.name}", elts, lambda x, y: (G.mul[x[0]][y[0]], H.mul[x[1]][y[1]]))


def compose(s, t):
    """(s t)(i) = s(t(i)): t first, as in the lesson."""
    return tuple(s[t[i]] for i in range(len(t)))


def perm_group(name, gens, size):
    ident = tuple(range(size))
    elts, todo = [ident], [ident]
    while todo:
        x = todo.pop()
        for g in gens:
            y = compose(x, g)
            if y not in elts:
                elts.append(y)
                todo.append(y)
    return Grp(name, elts, compose)


def cyc(size, *cycles):
    """A permutation of 0..size-1 from cycles written with points 1..size, as in the lesson."""
    p = list(range(size))
    for c in cycles:
        for k in range(len(c)):
            p[c[k] - 1] = c[(k + 1) % len(c)] - 1
    return tuple(p)


def subgroup_as_group(G, H, name):
    elts = [0] + sorted(x for x in H if x != 0)
    return Grp(name, elts, lambda a, b: G.mul[a][b])


def quotient(G, K, name):
    cosets = []
    for g in range(G.n):
        c = frozenset(G.mul[g][k] for k in K)
        if c not in cosets:
            cosets.append(c)
    cosets.sort(key=lambda c: 0 if 0 in c else 1)
    rep = {c: min(c) for c in cosets}
    return Grp(name, cosets, lambda a, b: frozenset(G.mul[G.mul[rep[a]][rep[b]]][k] for k in K))


# ---------------------------------------------------------------------------- homomorphisms

def homs(A, B):
    """All homomorphisms A -> B, as tuples of images."""
    gens = A.generators()
    out = []
    for images in product(range(B.n), repeat=len(gens)):
        f = {0: 0}
        todo, ok = [0], True
        while todo and ok:
            x = todo.pop()
            for g, img in zip(gens, images):
                y, v = A.mul[x][g], B.mul[f[x]][img]
                if y in f:
                    if f[y] != v:
                        ok = False
                        break
                else:
                    f[y] = v
                    todo.append(y)
        if ok:
            f = tuple(f[x] for x in range(A.n))
            assert all(f[A.mul[a][b]] == B.mul[f[a]][f[b]] for a in range(A.n) for b in range(A.n))
            out.append(f)
    return out


def auts(G):
    return [f for f in homs(G, G) if len(set(f)) == G.n]


def isomorphic(G, H):
    if G.n != H.n:
        return False
    return any(len(set(f)) == G.n for f in homs(G, H))


def structures(N, Q, G):
    """The extensions (i, pi) of N by Q with middle group G."""
    ins = [i for i in homs(N, G) if len(set(i)) == N.n]
    pis = [p for p in homs(G, Q) if len(set(p)) == Q.n]
    out = []
    for i in ins:
        image = set(i)
        for p in pis:
            if {g for g in range(G.n) if p[g] == 0} == image:
                out.append((i, p))
    return out


def classes(N, Q, G, autG=None):
    """Orbits of Aut(G) on the extensions of N by Q with middle group G (equivalence classes)."""
    autG = autG if autG is not None else auts(G)
    todo = set(structures(N, Q, G))
    orbits = []
    while todo:
        i, p = todo.pop()
        orbit = {(i, p)}
        for th in autG:
            thinv = [0] * G.n
            for g in range(G.n):
                thinv[th[g]] = g
            orbit.add((tuple(th[x] for x in i), tuple(p[thinv[g]] for g in range(G.n))))
        todo -= orbit
        orbits.append(orbit)
    return orbits


def equivalent(N, Q, G, E1, E2, autG):
    (i1, p1), (i2, p2) = E1, E2
    return any(tuple(th[x] for x in i1) == i2 and all(p2[th[g]] == p1[g] for g in range(G.n)) for th in autG)


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------- the small groups

C1, C2, C3, C4, C5, C6, C7, C8, C9 = (cyclic(n) for n in range(1, 10))
V4 = direct(C2, C2, "V4")
S3 = perm_group("S3", [cyc(3, (1, 2, 3)), cyc(3, (1, 2))], 3)
r4, s4 = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = perm_group("D4", [r4, s4], 4)
Q8 = perm_group("Q8", [cyc(8, (1, 2, 3, 4), (5, 6, 7, 8)), cyc(8, (1, 5, 3, 7), (2, 8, 4, 6))], 8)
C4xC2 = direct(C4, C2, "C4xC2")
C2cubed = direct(V4, C2, "C2^3")
C3xC3 = direct(C3, C3, "C3xC3")
A4 = perm_group("A4", [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))], 4)
S4 = perm_group("S4", [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))], 4)

# The groups of each order, up to isomorphism ([[grp.classification.order-up-to-7]], [[grp.classification.order-8]],
# [[grp.pgroups.order-p-squared]]). Taken as known; the script asserts that no two in a list are isomorphic.
SMALL = {1: [C1], 2: [C2], 3: [C3], 4: [C4, V4], 5: [C5], 6: [C6, S3], 7: [C7],
         8: [C8, C4xC2, C2cubed, D4, Q8], 9: [C9, C3xC3]}
for n, groups in SMALL.items():
    assert all(G.n == n for G in groups)
    sigs = [G.signature() for G in groups]
    assert len(set(sigs)) == len(sigs), n  # the signature names the group within its order
    for a in range(len(groups)):
        for b in range(a + 1, len(groups)):
            assert not isomorphic(groups[a], groups[b])
assert len(Q8.elts) == 8 and not Q8.is_abelian() and sum(1 for x in range(8) if Q8.order(x) == 2) == 1
assert len(D4.elts) == 8 and not D4.is_abelian() and len(S4.elts) == 24 and len(A4.elts) == 12


def name_of(G):
    for H in SMALL.get(G.n, []):
        if H.signature() == G.signature():
            return H.name
    raise AssertionError("unknown group")


AUT = {G.name: auts(G) for groups in SMALL.values() for G in groups}
assert [len(AUT[x]) for x in ("C8", "C4xC2", "C2^3", "D4", "Q8", "C9", "C3xC3")] == [4, 8, 168, 8, 24, 6, 48]


def class_table(N, Q):
    """Map: name of middle group -> number of equivalence classes on it."""
    out = {}
    for G in SMALL[N.n * Q.n]:
        k = len(classes(N, Q, G, AUT[G.name]))
        if k:
            out[G.name] = k
    return out


# ---------------------------------------------------------------------------- the pair

# grp.extensions.pair-two-ways-to-differ
# (a) kernel C3, quotient C2. In C6 = Z/6 the kernel is {0, 2, 4} and 1 lifts the generator; conjugation is trivial.
assert set(C6.elts[x] for x in range(6) if C6.order(x) in (1, 3)) == {0, 2, 4}
assert all(C6.conj(C6.el(1), C6.el(k)) == C6.el(k) for k in (0, 2, 4))
# In S3 the kernel is A3 = {e, (1 2 3), (1 3 2)}; a transposition inverts it.
rho, tau = S3.el(cyc(3, (1, 2, 3))), S3.el(cyc(3, (1, 2)))
A3 = S3.closure([rho])
assert len(A3) == 3 and S3.conj(tau, rho) == S3.inv[rho] and S3.inv[rho] == S3.el(cyc(3, (1, 3, 2)))
for t in range(6):
    if t not in A3:
        assert S3.conj(t, rho) == S3.inv[rho]  # every lift of the generator inverts
assert class_table(C3, C2) == {"C6": 1, "S3": 1}
# (b) kernel C2, quotient C2: in C4 = Z/4 the lifts 1, 3 of the generator have square 2; in V4 every lift has square e.
assert [C4.mul[t][t] for t in (1, 3)] == [2, 2]
assert all(V4.mul[t][t] == 0 for t in range(4))
assert class_table(C2, C2) == {"C4": 1, "V4": 1}
done("grp.extensions.pair-two-ways-to-differ")


# ---------------------------------------------------------------------------- statements

# grp.extensions.equivalence-is-isomorphism: on small instances, every morphism of extensions (a homomorphism
# G -> G' with theta.i = i' and pi'.theta = pi, between possibly different extensions on the same G) is bijective.
for N, Q in ((C2, C2), (C3, C3), (V4, C2), (C2, V4), (C4, C2)):
    for G in SMALL[N.n * Q.n]:
        st = structures(N, Q, G)
        ends = homs(G, G)
        for (i1, p1) in st:
            for (i2, p2) in st:
                for th in ends:
                    if tuple(th[x] for x in i1) == i2 and all(p2[th[g]] == p1[g] for g in range(G.n)):
                        assert len(set(th)) == G.n
done("grp.extensions.equivalence-is-isomorphism (instances)")


def outer_action(G, i, p, Q, N):
    """For abelian N: the automorphism of N by which each q in Q acts, as a tuple per q."""
    iinv = {i[x]: x for x in range(N.n)}
    act = {}
    for g in range(G.n):
        a = tuple(iinv[G.conj(g, i[x])] for x in range(N.n))
        q = p[g]
        assert act.setdefault(q, a) == a  # independent of the lift, since N is abelian
    return act


# grp.extensions.eg-outer-action: D4 over V4, S4 over A4, A4 x C2 over A4.
# S4 over A4: conjugation by (1 2) is an automorphism of A4 that is not inner.
A4inS4 = frozenset(S4.el(x) for x in A4.elts)
assert A4inS4 in S4.normal_subgroups()
t12 = S4.el(cyc(4, (1, 2)))
conj_t = {x: S4.conj(t12, x) for x in A4inS4}
inner = [{x: S4.conj(a, x) for x in A4inS4} for a in A4inS4]
assert conj_t not in inner
c123, c132 = S4.el(cyc(4, (1, 2, 3))), S4.el(cyc(4, (1, 3, 2)))
assert conj_t[c123] == c132
assert all(A4.conj(a, A4.el(cyc(4, (1, 2, 3)))) != A4.el(cyc(4, (1, 3, 2))) for a in range(12))
assert len(auts(A4)) == 24 and len(A4.centre()) == 1  # |Aut(A4)| = 24, |Inn(A4)| = 12, so Out(A4) = C2
# A4 x C2: an element (a, t) acts on A4 x 1 as conjugation by a, an inner automorphism.
A4xC2 = direct(A4, C2)
for g in range(A4xC2.n):
    a = A4xC2.elts[g][0]
    for x in range(12):
        assert A4xC2.conj(g, A4xC2.el((x, 0))) == A4xC2.el((A4.conj(a, x), 0))
assert not isomorphic(A4xC2, S4)
# the middle groups already differ: S4 has an element of order 4, A4 x C2 has elements of orders 1, 2, 3, 6 only
assert any(S4.order(g) == 4 for g in range(24))
assert {A4xC2.order(g) for g in range(24)} == {1, 2, 3, 6}
# the A4-class of (1 2 3): A4 = V <(1 2 3)> with V and <(1 2 3)> meeting in e, so the class is the set of conjugates
# by V, namely (1 2 3), (1 4 2), (1 3 4), (2 4 3); it does not contain (1 3 2)
a123 = A4.el(cyc(4, (1, 2, 3)))
VA4 = [A4.el(cyc(4, *c)) for c in ((), ((1, 2), (3, 4)), ((1, 3), (2, 4)), ((1, 4), (2, 3)))]
P3 = [0, a123, A4.mul[a123][a123]]
assert len({A4.mul[v][x] for v in VA4 for x in P3}) == 12 and set(VA4) & set(P3) == {0}
assert [A4.conj(v, a123) for v in VA4] == [A4.el(cyc(4, c)) for c in ((1, 2, 3), (1, 4, 2), (1, 3, 4), (2, 4, 3))]
assert {A4.conj(g, a123) for g in range(12)} == set(A4.conj(v, a123) for v in VA4)
assert A4.el(cyc(4, (1, 3, 2))) not in {A4.conj(g, a123) for g in range(12)}
done("grp.extensions.eg-outer-action (A4 by C2)")


# grp.extensions.count-classes-on-a-middle-group: for every (N, Q, G) below, and every normal K of G, the number
# of classes with kernel image exactly K equals |Aut(K)||Aut(G/K)| / |image of Aut(G)_K|.
def check_count_theorem(N, Q, G):
    autG = AUT[G.name]
    total = 0
    for K in G.normal_subgroups():
        if len(K) != N.n:
            continue
        st = [(i, p) for (i, p) in structures(N, Q, G) if frozenset(i) == K]
        if not st:
            continue
        # orbits among these, by direct search for equivalences
        reps = []
        for E in st:
            if not any(equivalent(N, Q, G, R, E, autG) for R in reps):
                reps.append(E)
        Kg = subgroup_as_group(G, K, "K")
        GK = quotient(G, K, "G/K")
        image = set()
        for th in autG:
            if all(th[k] in K for k in K):
                res = tuple(Kg.el(th[Kg.elts[x]]) for x in range(Kg.n))
                ind = tuple(GK.el(frozenset(th[g] for g in GK.elts[c])) for c in range(GK.n))
                image.add((res, ind))
        P = len(auts(Kg)) * len(auts(GK))
        assert P % len(image) == 0 and P // len(image) == len(reps), (G.name, sorted(K))
        total += len(reps)
    return total


for N, Q in ((C2, C2), (C2, C3), (C3, C2), (C3, C3), (V4, C2), (C4, C2), (C2, V4), (C2, C4)):
    for G in SMALL[N.n * Q.n]:
        check_count_theorem(N, Q, G)
done("grp.extensions.count-classes-on-a-middle-group (instances)")


# grp.extensions.twisted-classes and the change of the action under a twist, on D4 with a kernel V4.
Kd = frozenset(D4.el(x) for x in (tuple(range(4)), compose(r4, r4), s4, compose(compose(r4, r4), s4)))
assert Kd in D4.normal_subgroups()
r2, s, r2s = D4.el(compose(r4, r4)), D4.el(s4), D4.el(compose(compose(r4, r4), s4))
piD = tuple(0 if g in Kd else 1 for g in range(8))
E1 = ((0, r2, s, r2s), piD)  # V4 = {e, a, b, c} with a = (1,0), b = (0,1), c = (1,1)
assert V4.elts == [(0, 0), (0, 1), (1, 0), (1, 1)]  # so index 1 is (0,1), 2 is (1,0), 3 is (1,1)
# write a = index 1, b = index 2, c = index 3
act1 = outer_action(D4, E1[0], E1[1], C2, V4)
assert act1[1] == (0, 1, 3, 2)  # fixes a, swaps b and c
alpha = (0, 2, 1, 3)  # the automorphism of V4 swapping a and b
alpha_inv = alpha
E2 = (tuple(E1[0][alpha_inv[x]] for x in range(4)), piD)  # i o alpha^{-1}
act2 = outer_action(D4, E2[0], E2[1], C2, V4)
assert act2[1] == (0, 3, 2, 1)  # fixes b, swaps a and c
assert act2[1] == tuple(alpha[act1[1][alpha_inv[x]]] for x in range(4))  # alpha psi alpha^{-1}
assert not equivalent(V4, C2, D4, E1, E2, AUT["D4"])
# grp.extensions.eg-outer-action, the D4 case: r fixes r^2 and swaps s and r^2 s; two extensions on (D4, K) whose
# actions fix different elements have the same middle group and image and are not equivalent (E1 and E2 above).
assert D4.conj(D4.el(r4), r2) == r2 and D4.conj(D4.el(r4), s) == r2s and D4.conj(D4.el(r4), r2s) == s
assert frozenset(E1[0]) == frozenset(E2[0]) == Kd and E1[1] == E2[1]
done("grp.extensions.eg-outer-action (V4 in D4)")
assert class_table(V4, C2) == {"C4xC2": 3, "C2^3": 1, "D4": 3}
done("grp.extensions.twisted-classes (instance on D4)")
done("grp.extensions.outer-action (instances on D4, S4, A4 x C2)")


# ---------------------------------------------------------------------------- examples

# grp.extensions.eg-extensions-of-c2-by-c2: exactly two classes, on C4 and on V4, told apart by the square of a lift.
st = structures(C2, C2, C4) + structures(C2, C2, V4)
assert len(classes(C2, C2, C4, AUT["C4"])) == 1 and len(classes(C2, C2, V4, AUT["V4"])) == 1
for G in (C4, V4):
    for (i, p) in structures(C2, C2, G):
        sq = {G.mul[t][t] for t in range(G.n) if p[t] == 1}
        assert len(sq) == 1  # every lift of the generator has the same square
        assert sq == ({i[1]} if G is C4 else {0})
done("grp.extensions.eg-extensions-of-c2-by-c2")


# grp.extensions.eg-c9-two-ways: i(n) = 3n, pi_1(x) = x mod 3, pi_2(x) = -x mod 3; not equivalent; and C3 x C3 once.
i9 = tuple(3 * n % 9 for n in range(3))
p1 = tuple(x % 3 for x in range(9))
p2 = tuple((-x) % 3 for x in range(9))
assert (i9, p1) in structures(C3, C3, C9) and (i9, p2) in structures(C3, C3, C9)
assert not equivalent(C3, C3, C9, (i9, p1), (i9, p2), AUT["C9"])
# an automorphism x -> u x fixes i(N) pointwise iff u = 1 mod 3, and pi_2(u x) = pi_1(x) iff u = -1 mod 3
for u in (1, 2, 4, 5, 7, 8):
    fixes = all(u * 3 * n % 9 == 3 * n % 9 for n in range(3))
    assert fixes == (u % 3 == 1)
    assert all(p2[u * x % 9] == p1[x] for x in range(9)) == (u % 3 == 2)
assert class_table(C3, C3) == {"C9": 2, "C3xC3": 1}
# C3 x C3 = F_3^2: the automorphisms are exactly the invertible matrices acting on column vectors; they permute the
# four lines transitively; those fixing K = span(1, 0) are upper triangular, and their diagonals (a, d) give every pair.
def mat_map(G, p, a, b, c, d):
    return tuple(G.el(((a * x + b * y) % p, (c * x + d * y) % p)) for (x, y) in G.elts)
mats = {(a, b, c, d) for a, b, c, d in product(range(3), repeat=4) if (a * d - b * c) % 3}
assert {mat_map(C3xC3, 3, *m) for m in mats} == set(AUT["C3xC3"]) and len(mats) == 48
lines3 = [H for H in C3xC3.subgroups() if len(H) == 3]
K3 = frozenset(C3xC3.el((x, 0)) for x in range(3))
assert len(lines3) == 4 and {frozenset(f[h] for h in K3) for f in AUT["C3xC3"]} == set(lines3)
stab = [m for m in mats if frozenset(mat_map(C3xC3, 3, *m)[h] for h in K3) == K3]
assert all(m[2] == 0 for m in stab) and {(m[0], m[3]) for m in stab} == {(1, 1), (1, 2), (2, 1), (2, 2)}
done("grp.extensions.eg-c9-two-ways")


# ---------------------------------------------------------------------------- false statements

# grp.extensions.false-kernel-and-quotient-determine-group: C4 and V4; below order 4 one group per order.
assert not isomorphic(C4, V4)
assert all(len(SMALL[n]) == 1 for n in (1, 2, 3))
done("grp.extensions.false-kernel-and-quotient-determine-group")

# grp.extensions.false-isomorphic-middle-groups-equivalent
# Below order 8: no middle group carries two classes, for any N and Q.
for n in range(1, 8):
    for a in range(1, n + 1):
        if n % a:
            continue
        for N in SMALL[a]:
            for Q in SMALL[n // a]:
                assert all(k <= 1 for k in class_table(N, Q).values()), (N.name, Q.name)
# Order 8: kernel V4, quotient C2. The three classes on C4 x C2 are told apart by the square of a lift.
on = classes(V4, C2, C4xC2, AUT["C4xC2"])
assert len(on) == 3
squares = []
for orbit in on:
    vals = set()
    for (i, p) in orbit:
        iinv = {i[x]: x for x in range(4)}
        sq = {iinv[C4xC2.mul[t][t]] for t in range(8) if p[t] == 1}
        assert len(sq) == 1
        vals.add(sq.pop())
    squares.append(vals)
# within one class the square is fixed (as an element of V4); the three classes give a, b, c
assert all(len(v) == 1 for v in squares) and sorted(min(v) for v in squares) == [1, 2, 3]
# the action is trivial in all three: C4 x C2 is abelian. Trivial action overall: C2^3 once and C4 x C2 three
# times (the abelian middle groups), so 4 classes; D4 carries the non-trivial actions.
assert C4xC2.is_abelian() and C2cubed.is_abelian() and not D4.is_abelian()
assert class_table(V4, C2)["C2^3"] + class_table(V4, C2)["C4xC2"] == 4
# Order 6, split by cases. (2, 3): only C6 is a middle group, since S3 has no normal subgroup of order 2 (its three
# subgroups of order 2 are conjugate); C6 has one subgroup of order 2, {0, 3}, and -x fixes it and inverts C6/{0,3}.
assert class_table(C2, C3) == {"C6": 1}
S3_ord2 = [H for H in S3.subgroups() if len(H) == 2]
assert len(S3_ord2) == 3 and not any(len(H) == 2 for H in S3.normal_subgroups())
assert {frozenset(S3.conj(g, h) for h in S3_ord2[0]) for g in range(6)} == set(S3_ord2)
assert [sorted(H) for H in C6.subgroups() if len(H) == 2] == [[0, 3]]
assert (-3) % 6 == 3 and all(((-x) % 6) % 3 == (-x) % 3 for x in range(6))  # -x on C6/{0,3} = Z/3 is -x
# (3, 2): C6 and S3, each with one subgroup of order 3; -x inverts {0, 2, 4} and fixes C6/{0,2,4}; a transposition
# inverts A3 and fixes S3/A3 (a group of order 2 has only the identity automorphism).
assert class_table(C3, C2) == {"C6": 1, "S3": 1}
assert [sorted(H) for H in C6.subgroups() if len(H) == 3] == [[0, 2, 4]]
assert [H for H in S3.subgroups() if len(H) == 3] == [A3]
assert [(-x) % 6 for x in (0, 2, 4)] == [0, 4, 2] and all(((-x) % 6) % 2 == x % 2 for x in range(6))
assert S3.conj(tau, rho) == S3.inv[rho] and len(auts(C2)) == 1
# with N and Q of prime order the least witness has order 9: orders 4 and 6 give one class per group (above)
assert class_table(C3, C3)["C9"] == 2
done("grp.extensions.false-isomorphic-middle-groups-equivalent")


# grp.extensions.false-isomorphic-kernels-isomorphic-quotients
def pairs(G):
    out = []
    for K in G.normal_subgroups():
        out.append((K, name_of(subgroup_as_group(G, K, "K")), name_of(quotient(G, K, "Q"))))
    return out


M1 = frozenset(C4xC2.el(x) for x in [(0, 0), (2, 0)])
M2 = frozenset(C4xC2.el(x) for x in [(0, 0), (0, 1)])
L1 = C4xC2.closure([C4xC2.el((1, 0))])
L2 = C4xC2.closure([C4xC2.el((2, 0)), C4xC2.el((0, 1))])
pc = {K: (a, b) for K, a, b in pairs(C4xC2)}
assert pc[M1] == ("C2", "V4") and pc[M2] == ("C2", "C4")
assert pc[L1] == ("C4", "C2") and pc[L2] == ("V4", "C2")
for n in range(1, 8):
    for G in SMALL[n]:
        pp = pairs(G)
        for (_, a, b) in pp:
            for (_, c, d) in pp:
                assert (a == c) == (b == d), (G.name, a, b, c, d)  # same kernel type iff same quotient type
done("grp.extensions.false-isomorphic-kernels-isomorphic-quotients")


# grp.extensions.false-five-lemma-kernel-into-kernel and grp.extensions.false-five-lemma-without-quotient
# V4 = {e, n, t, tn} with n = (1,0), t = (0,1); N = <n>, pi kills n.
n_, t_, tn_ = V4.el((1, 0)), V4.el((0, 1)), V4.el((1, 1))
iV = (0, n_)
pV = tuple(V4.elts[g][1] for g in range(4))
assert (iV, pV) in structures(C2, C2, V4)
kill_n = {0: 0, n_: 0, t_: t_, tn_: t_}
th = tuple(kill_n[g] for g in range(4))
assert th in homs(V4, V4) and all(th[x] in set(iV) for x in iV) and all(pV[th[g]] == pV[g] for g in range(4))
assert len(set(th)) < 4
done("grp.extensions.false-five-lemma-kernel-into-kernel")
kill_t = {0: 0, n_: n_, t_: 0, tn_: n_}
th = tuple(kill_t[g] for g in range(4))
assert th in homs(V4, V4) and tuple(th[x] for x in iV) == iV and len(set(th)) < 4
assert any(pV[th[g]] != pV[g] for g in range(4))
done("grp.extensions.false-five-lemma-without-quotient")


# grp.extensions.false-lifts-give-an-action: G = S3 x C2, N = S3 x 1, s(t) = ((1 2 3), t).
G12 = direct(S3, C2)
st_ = G12.el((rho, 1))
st2 = G12.mul[st_][st_]
assert G12.elts[st2] == (S3.mul[rho][rho], 0)
cs = [G12.conj(st_, G12.el((x, 0))) for x in range(6)]
css = [G12.conj(st_, cs[x]) for x in range(6)]
assert any(css[x] != G12.el((x, 0)) for x in range(6))  # c_{s(t)} c_{s(t)} is not the identity = c_{s(t^2)}
assert S3.mul[rho][rho] not in S3.centre()
# changing the lift: s(t) = (e, t) does give a homomorphism C2 -> Aut(N)
assert all(G12.conj(G12.el((0, 1)), G12.el((x, 0))) == G12.el((x, 0)) for x in range(6))
done("grp.extensions.false-lifts-give-an-action")


# ---------------------------------------------------------------------------- exercises

# x...01: the action of the quotient on the kernel in D4 over <r>, Q8 over <i>, C4 x C2 over C4 x 1.
rD, sD = D4.el(r4), D4.el(s4)
assert all(D4.conj(g, rD) == D4.inv[rD] for g in range(8) if g not in D4.closure([rD]))
iQ = Q8.el(cyc(8, (1, 2, 3, 4), (5, 6, 7, 8)))
jQ = Q8.el(cyc(8, (1, 5, 3, 7), (2, 8, 4, 6)))
assert Q8.order(iQ) == 4
assert all(Q8.conj(g, iQ) == Q8.inv[iQ] for g in range(8) if g not in Q8.closure([iQ]))
assert all(C4xC2.conj(g, C4xC2.el((1, 0))) == C4xC2.el((1, 0)) for g in range(8))
assert sum(1 for g in range(8) if D4.order(g) == 2) == 5 and sum(1 for g in range(8) if Q8.order(g) == 2) == 1
assert all(Q8.mul[g][g] == Q8.mul[iQ][iQ] for g in range(8) if g not in Q8.closure([iQ]))  # squares are -1
done("x.grp.extensions.extension-problem.01")

# x...03: for each group of order 8, the pairs (N, G/N) for proper non-trivial normal N.
expected = {
    "C8": {("C2", "C4"), ("C4", "C2")},
    "C4xC2": {("C2", "V4"), ("C2", "C4"), ("C4", "C2"), ("V4", "C2")},
    "C2^3": {("C2", "V4"), ("V4", "C2")},
    "D4": {("C2", "V4"), ("C4", "C2"), ("V4", "C2")},
    "Q8": {("C2", "V4"), ("C4", "C2")},
}
for G in SMALL[8]:
    got = {(a, b) for (K, a, b) in pairs(G) if 1 < len(K) < 8}
    assert got == expected[G.name], (G.name, got)
assert sorted(len(K) for K in D4.normal_subgroups()) == [1, 2, 4, 4, 4, 8]
assert sorted(len(K) for K in Q8.normal_subgroups()) == [1, 2, 4, 4, 4, 8]
assert sorted(len(K) for K in C4xC2.normal_subgroups()) == [1, 2, 2, 2, 4, 4, 4, 8]
assert sorted(len(K) for K in C2cubed.normal_subgroups()) == [1] + [2] * 7 + [4] * 7 + [8]
done("x.grp.extensions.extension-problem.03")

# x...04: self-equivalences of (i9, p1): x -> u x with u = 1 mod 3, three of them; Hom(C3, C3) has 3 elements.
selfeq = [th for th in AUT["C9"] if tuple(th[x] for x in i9) == i9 and all(p1[th[g]] == p1[g] for g in range(9))]
assert sorted(th[1] for th in selfeq) == [1, 4, 7]
assert len(homs(C3, C3)) == 3
done("x.grp.extensions.extension-problem.04")

# x...05: isomorphic middle groups with kernels matched, different actions: D4 with E1 and E2 above.
assert act1[1] != act2[1]
assert rD not in Kd and D4.conj(rD, s) == r2s and D4.conj(rD, r2) == r2
done("x.grp.extensions.extension-problem.05")

# x...06: S3 has kernel A3 and quotient C2, both abelian, and trivial centre; groups of order < 6 are abelian.
assert S3.centre() == [0] and all(G.is_abelian() for n in range(1, 6) for G in SMALL[n])
done("x.grp.extensions.extension-problem.06")

# x...09 (instances only, so the unit is not marked script): Z -> Z -> Z/n with pi and -pi; the identity is the
# only candidate, and it works iff -x = x mod n for all x, which holds exactly for n = 1, 2 (checked for n <= 60).
for n in range(1, 61):
    assert all((-x) % n == x % n for x in range(n)) == (n in (1, 2))
done("x.grp.extensions.extension-problem.09 (instances, n <= 60)")

# x...10: N = C2 has Aut(N) trivial; C4 is an extension of C2 by C2 not isomorphic to C2 x C2; N trivial fails.
assert len(auts(C2)) == 1 and not isomorphic(C4, V4) and len(auts(C1)) == 1
done("x.grp.extensions.extension-problem.10")

# x...12: kernel C2, quotient C4: one class on C8 and one on C4 x C2; no other group of order 8 is a middle group.
assert class_table(C2, C4) == {"C8": 1, "C4xC2": 1}
sig = {C4xC2.el((1, 0)): C4xC2.el((1, 1)), C4xC2.el((0, 1)): C4xC2.el((2, 1))}
sigma = [f for f in AUT["C4xC2"] if all(f[x] == y for x, y in sig.items())]
assert len(sigma) == 1
K1c, K2c = frozenset([0, C4xC2.el((0, 1))]), frozenset([0, C4xC2.el((2, 1))])
assert frozenset(sigma[0][k] for k in K1c) == K2c
inv8 = [C4xC2.inv[g] for g in range(8)]
assert inv8 in [list(f) for f in AUT["C4xC2"]]
done("x.grp.extensions.extension-problem.12")

# x...13: all extensions of V4 by C2: 7 classes; C2^3 once, C4 x C2 three times, D4 three times.
tab = class_table(V4, C2)
assert tab == {"C2^3": 1, "C4xC2": 3, "D4": 3} and sum(tab.values()) == 7
assert len(auts(V4)) == 6
v4s = {G.name: [K for K in G.normal_subgroups() if len(K) == 4 and name_of(subgroup_as_group(G, K, "K")) == "V4"]
       for G in SMALL[8]}
assert {k: len(v) for k, v in v4s.items()} == {"C8": 0, "C4xC2": 1, "C2^3": 7, "D4": 2, "Q8": 0}
K1, K2 = v4s["D4"]
assert any(frozenset(th[k] for k in K1) == K2 for th in AUT["D4"])
# the automorphism r -> r, s -> rs of D4 carries {e, r^2, s, r^2 s} to {e, r^2, rs, r^3 s}
rs = D4.mul[rD][sD]
phi = [f for f in AUT["D4"] if f[rD] == rD and f[sD] == rs]
assert len(phi) == 1 and frozenset(phi[0][k] for k in Kd) == frozenset([0, r2, rs, D4.mul[D4.power(rD, 3)][sD]])
# every automorphism of D4 fixes r^2, and every automorphism of C4 x C2 fixes x^2
assert all(f[r2] == r2 for f in AUT["D4"]) and all(f[C4xC2.el((2, 0))] == C4xC2.el((2, 0)) for f in AUT["C4xC2"])
# x -> x, y -> x^2 y is an automorphism of C4 x C2 swapping y and x^2 y
sw = [f for f in AUT["C4xC2"] if f[C4xC2.el((1, 0))] == C4xC2.el((1, 0)) and f[C4xC2.el((0, 1))] == C4xC2.el((2, 1))]
assert len(sw) == 1 and sw[0][C4xC2.el((2, 1))] == C4xC2.el((0, 1))
# the squares of C4 x C2 are {e, x^2}
assert {C4xC2.mul[g][g] for g in range(8)} == {0, C4xC2.el((2, 0))}
# cross-check by normalised cocycles of C2 = {1, t} with values in V4: f is fixed by f(t, t) = c, and the
# cocycle identity at (t, t, t) reads t.c = c. Coboundaries: c = b + t.b. Count classes for each action.
total = 0
for act in auts(V4):
    if not all(act[act[x]] == x for x in range(4)):
        continue  # not an action of C2
    Z = [c for c in range(4) if act[c] == c]
    B = {V4.mul[b][act[b]] for b in range(4)}
    total += len(Z) // len(B)
assert total == 7
done("x.grp.extensions.extension-problem.13")

# x...14: the explore exercise. Kernel C_p, quotient C_p: p classes and 2 middle groups, p = 2, 3, 5.
assert class_table(C2, C2) == {"C4": 1, "V4": 1}
assert class_table(C3, C3) == {"C9": 2, "C3xC3": 1}
C25, C5xC5 = cyclic(25), direct(C5, C5, "C5xC5")
A25, A55 = auts(C25), auts(C5xC5)
assert (len(A25), len(A55)) == (20, 480)
assert len(classes(C5, C5, C25, A25)) == 4 and len(classes(C5, C5, C5xC5, A55)) == 1
assert len(structures(C5, C5, C25)) == 16 and len(structures(C5, C5, C5xC5)) == 96
# the invariant c = i^{-1}(t^p) for a lift t of the generator 1 of Q separates the classes on C_{p^2}
for p_, G, AG in ((3, C9, AUT["C9"]), (5, C25, A25)):
    seen = []
    for orbit in classes(cyclic(p_), cyclic(p_), G, AG):
        cs_ = set()
        for (i, p) in orbit:
            iinv = {i[x]: x for x in range(p_)}
            vals = {iinv[G.power(t, p_)] for t in range(G.n) if p[t] == 1}
            assert len(vals) == 1
            cs_ |= vals
        assert len(cs_) == 1
        seen.append(cs_.pop())
    assert sorted(seen) == list(range(1, p_))
# each class has p self-equivalences
for p_, G, AG in ((5, C25, A25), (5, C5xC5, A55)):
    for (i, p) in structures(cyclic(p_), cyclic(p_), G)[:4]:
        assert sum(1 for th in AG if tuple(th[x] for x in i) == i and all(p[th[g]] == p[g] for g in range(G.n))) == p_
done("x.grp.extensions.extension-problem.14 (p = 2, 3, 5)")


# x...15: the self-equivalences of an extension with abelian kernel correspond to derivations (instances).
def derivations(Q, N, act):
    """act[q] is the automorphism of N (a tuple) by which q acts; N is written with its table."""
    out = []
    for d in product(range(N.n), repeat=Q.n):
        if all(d[Q.mul[x][y]] == N.mul[d[x]][act[x][d[y]]] for x in range(Q.n) for y in range(Q.n)):
            out.append(d)
    return out


n15 = 0
for (N, Q, G) in ((C3, C3, C9), (V4, C2, D4), (V4, C2, C4xC2), (C3, C2, S3), (C2, C2, V4), (C4, C2, Q8)):
    for (i, p) in structures(N, Q, G)[:3]:
        n15 += 1
        act = outer_action(G, i, p, Q, N)
        selfeq = [th for th in AUT[G.name]
                  if tuple(th[x] for x in i) == i and all(p[th[g]] == p[g] for g in range(G.n))]
        der = derivations(Q, N, act)
        assert len(selfeq) == len(der)
        iinv = {i[x]: x for x in range(N.n)}
        from_theta = {tuple(iinv[G.mul[th[g]][G.inv[g]]] for g in range(G.n)) for th in selfeq}  # theta(g) g^-1
        lifted = {tuple(d[p[g]] for g in range(G.n)) for d in der}
        assert from_theta == lifted
assert n15 == 17
done("x.grp.extensions.extension-problem.15 (instances)")

# x...16 and x...17, instances: N = S3 has trivial centre and only inner automorphisms. The groups of order 12 are
# C12, C6 x C2, A4, D6 (isomorphic to S3 x C2) and the dicyclic group C3 x| C4; only S3 x C2 has a normal
# subgroup isomorphic to S3, and it carries one class of extensions of S3 by C2.
assert len(auts(S3)) == 6 and S3.centre() == [0]
Dic3 = Grp("Dic3", [(a, b) for a in range(3) for b in range(4)],
           lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 3, (x[1] + y[1]) % 4))
D6 = perm_group("D6", [cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))], 6)
S3xC2 = direct(S3, C2)
assert isomorphic(D6, S3xC2) and not Dic3.is_abelian() and len(Dic3.centre()) == 2
for G in (cyclic(12), direct(C6, C2), A4, Dic3):
    assert not any(isomorphic(subgroup_as_group(G, K, "K"), S3) for K in G.normal_subgroups() if len(K) == 6)
assert len(classes(S3, C2, S3xC2)) == 1
done("x.grp.extensions.extension-problem.16 and .17 (instances)")

print("all checks passed")
