"""Checks of the concrete claims in 04-central-extensions.md.

Run from the cluster directory: python3 checks/central_extensions.py
Plain Python, no libraries beyond the standard one. Groups are explicit sets of elements
with a multiplication. Permutations are tuples p with p[i] the image of i (points numbered
from 0 here, from 1 in the lesson) and compose right to left: (p q)(i) = p(q(i)).
Commutators follow grp.solvable.commutator: [a, b] = a b a^-1 b^-1.
Cocycles for the trivial action: f(y,z) + f(x,yz) = f(x,y) + f(xy,z); the group of a
cocycle has product (a, x)(b, y) = (a + b + f(x, y), xy).
"""
from itertools import product
from math import gcd


def done(unit):
    print("ok", unit)


class Group:
    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        assert e in self.elements
        self._inv = {}
        for g in self.elements:
            self._inv[g] = next(h for h in self.elements if mul(g, h) == e)

    def __len__(self):
        return len(self.elements)

    def inv(self, g):
        return self._inv[g]

    def comm(self, a, b):
        return self.mul(self.mul(self.mul(a, b), self.inv(a)), self.inv(b))

    def power(self, g, k):
        x = self.e
        for _ in range(k):
            x = self.mul(x, g)
        return x

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def exponent(self):
        out = 1
        for g in self.elements:
            o = self.order(g)
            out = out * o // gcd(out, o)
        return out

    def centre(self):
        return frozenset(z for z in self.elements
                         if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elements for b in self.elements)

    def closure(self, gens):
        out = {self.e}
        frontier = [self.e]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = self.mul(x, g)
                if y not in out:
                    out.add(y)
                    frontier.append(y)
        return frozenset(out)

    def subgroups(self):
        cyclic = {self.closure([g]) for g in self.elements}
        subs = set(cyclic)
        frontier = list(cyclic)
        while frontier:
            a = frontier.pop()
            for c in cyclic:
                if not c <= a:
                    j = self.closure(list(a | c))
                    if j not in subs:
                        subs.add(j)
                        frontier.append(j)
        return subs

    def is_normal(self, h):
        return all(self.mul(self.mul(g, x), self.inv(g)) in h for g in self.elements for x in h)

    def complements(self, n):
        n = frozenset(n)
        return [k for k in self.subgroups()
                if len(k) * len(n) == len(self) and k & n == frozenset([self.e])]

    def count_order(self, k):
        return sum(1 for g in self.elements if self.order(g) == k)

    def derived_subgroup(self):
        return self.closure([self.comm(a, b) for a in self.elements for b in self.elements])


def name_order_8(G):
    """The five groups of order 8, told apart by abelian or not and element orders."""
    assert len(G) == 8
    if G.is_abelian():
        if G.count_order(8):
            return "C8"
        return "C2^3" if G.exponent() == 2 else "C4xC2"
    return {2: "D4", 6: "Q8"}[G.count_order(4)]


# ---------- concrete groups ----------

def quat_mul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, I, J, K = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
NEG = lambda q: tuple(-t for t in q)
Q8 = Group([ONE, NEG(ONE), I, NEG(I), J, NEG(J), K, NEG(K)], quat_mul, ONE)


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(q)))


def perm_group(gens, n):
    e = tuple(range(n))
    elems = {e}
    frontier = [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = compose(g, x)
            if y not in elems:
                elems.add(y)
                frontier.append(y)
    return Group(sorted(elems), compose, e)


R = (1, 2, 3, 0)     # r = (1 2 3 4)
S = (0, 3, 2, 1)     # s = (2 4)
D4 = perm_group([R, S], 4)
S3 = perm_group([(1, 0, 2), (1, 2, 0)], 3)
C4xC2 = Group([(a, b) for a in range(4) for b in range(2)],
              lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2), (0, 0))

# ---------- cocycles for the trivial action ----------

V4 = [(0, 0), (1, 0), (0, 1), (1, 1)]          # F_2^2, e1 = (1,0), e2 = (0,1)
E1, E2, E12 = (1, 0), (0, 1), (1, 1)


def add2(x, y):
    return ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)


def cyclic(n):
    return list(range(n)), (lambda x, y: (x + y) % n), 0


def cocycles(Q, add, zero, m):
    """All normalised 2-cocycles Q x Q -> Z/m for the trivial action, by brute force."""
    nz = [x for x in Q if x != zero]
    keys = [(x, y) for x in nz for y in nz]
    out = []
    for vals in product(range(m), repeat=len(keys)):
        f = {(x, y): 0 for x in Q for y in Q}
        f.update(zip(keys, vals))
        if all((f[y, z] + f[x, add(y, z)] - f[x, y] - f[add(x, y), z]) % m == 0
               for x in nz for y in nz for z in nz):
            out.append(f)
    return out


def coboundaries(Q, add, zero, m):
    nz = [x for x in Q if x != zero]
    out = set()
    for vals in product(range(m), repeat=len(nz)):
        c = {zero: 0}
        c.update(zip(nz, vals))
        out.add(tuple(sorted(((x, y), (c[x] + c[y] - c[add(x, y)]) % m) for x in Q for y in Q)))
    return out


def key(f):
    return tuple(sorted(f.items()))


def classes(Q, add, zero, m):
    Z = cocycles(Q, add, zero, m)
    B = coboundaries(Q, add, zero, m)
    zkeys = {key(f) for f in Z}
    assert all(b in zkeys for b in B)
    seen, reps = set(), []
    for f in Z:
        if key(f) in seen:
            continue
        reps.append(f)
        for b in B:
            bd = dict(b)
            seen.add(key({k: (f[k] + bd[k]) % m for k in f}))
    assert len(reps) * len(B) == len(Z)
    return Z, B, reps


def group_of(f, Q, add, zero, m):
    """The group G_f on Z/m x Q with (a,x)(b,y) = (a + b + f(x,y), x + y)."""
    return Group([(a, x) for a in range(m) for x in Q],
                 lambda g, h: ((g[0] + h[0] + f[g[1], h[1]]) % m, add(g[1], h[1])),
                 (0, zero))


def q_and_c(f, Q, add, zero, m):
    G = group_of(f, Q, add, zero, m)
    q = {x: G.power((0, x), 2)[0] for x in Q}
    c = {(x, y): G.comm((0, x), (0, y))[0] for x in Q for y in Q}
    return G, q, c


def forms_on_f2_2():
    """alpha x1 + beta x2 + gamma x1 x2 as a dict, keyed by (alpha, beta, gamma)."""
    return {(al, be, ga): {x: (al * x[0] + be * x[1] + ga * x[0] * x[1]) % 2 for x in V4}
            for al in range(2) for be in range(2) for ga in range(2)}


def extension_data(G, kernel, quotient_of):
    """For a group G with central subgroup kernel of order 2 and a map to F_2^2,
    return the square-of-lift function q and the commutator pairing c (values in {0,1})."""
    kernel = list(kernel)
    nontriv = next(z for z in kernel if z != G.e)
    val = {G.e: 0, nontriv: 1}
    lifts = {x: [g for g in G.elements if quotient_of(g) == x] for x in V4}
    q, c = {}, {}
    for x in V4:
        sq = {val[G.power(g, 2)] for g in lifts[x]}
        assert len(sq) == 1
        q[x] = sq.pop()
        for y in V4:
            cs = {val[G.comm(g, h)] for g in lifts[x] for h in lifts[y]}
            assert len(cs) == 1
            c[x, y] = cs.pop()
    return q, c


# ================= the pair =================
u = "grp.extensions.pair-q8-and-c4xc2-over-c2"
Kc = [(0, 0), (2, 0)]
quot_c = lambda g: (g[0] % 2, g[1])
qa, ca = extension_data(C4xC2, Kc, quot_c)
assert all(v == 0 for v in ca.values())                       # lifts always commute
assert qa == {(0, 0): 0, (1, 0): 1, (0, 1): 0, (1, 1): 1}       # (1,0)^2 = (2,0)
assert C4xC2.complements(Kc) == []                              # non-split
assert sum(1 for g in C4xC2.elements if C4xC2.order(g) == 2 and g not in Kc) == 2
Kq = [ONE, NEG(ONE)]
quot_q = {ONE: (0, 0), NEG(ONE): (0, 0), I: E1, NEG(I): E1, J: E2, NEG(J): E2, K: E12, NEG(K): E12}
qb, cb = extension_data(Q8, Kq, lambda g: quot_q[g])
for x in V4:
    for y in V4:
        assert cb[x, y] == (1 if (x != y and x != (0, 0) and y != (0, 0)) else 0)
assert quat_mul(I, J) == K and quat_mul(J, I) == NEG(K)
assert Q8.comm(I, J) == NEG(ONE)
assert Q8.complements(Kq) == []
assert [g for g in Q8.elements if Q8.order(g) == 2] == [NEG(ONE)]
assert Q8.centre() == frozenset(Kq) and C4xC2.is_abelian()
# doubling a lift depends only on the coset; it separates the coset of (0,1) from the other two only
dbl = {}
for g in C4xC2.elements:
    d = C4xC2.mul(g, g)
    assert d in Kc and dbl.setdefault(quot_c(g), d) == d
assert dbl == {(0, 0): (0, 0), (1, 0): (2, 0), (0, 1): (0, 0), (1, 1): (2, 0)}
done(u)

# ================= examples =================
u = "grp.extensions.eg-groups-over-their-centres"
r2 = compose(R, R)
assert D4.centre() == frozenset([D4.e, r2])
assert Q8.centre() == frozenset([ONE, NEG(ONE)])
for G in (D4, Q8):
    Z = G.centre()
    assert all(G.power(g, 2) in Z for g in G.elements)        # G/Z has exponent 2, order 4: V4
assert S3.centre() == frozenset([S3.e])
assert len(D4) == 8 and not D4.is_abelian() and not Q8.is_abelian()
done(u)

u = "grp.extensions.eg-cyclic-by-cyclic"
# kernel C_m, quotient C_n, trivial action: gcd(m, n) classes, all middle groups abelian
for m, n in [(2, 2), (3, 3), (2, 3), (3, 2), (2, 4), (4, 2), (6, 2), (2, 5)]:
    Qn, addn, zn = cyclic(n)
    Z, B, reps = classes(Qn, addn, zn, m)
    assert len(reps) == gcd(m, n), (m, n)
    for f in reps:
        assert group_of(f, Qn, addn, zn, m).is_abelian()
Q2, add_2, z2 = cyclic(2)
assert sorted(name_order_8(group_of(f, *cyclic(4), 2)) for f in classes(*cyclic(4), 2)[2]) == ["C4xC2", "C8"]
names4 = []
for f in classes(Q2, add_2, z2, 2)[2]:
    G = group_of(f, Q2, add_2, z2, 2)
    names4.append("C4" if any(G.order(g) == 4 for g in G.elements) else "V4")
assert sorted(names4) == ["C4", "V4"]
Q3, add_3, z3 = cyclic(3)
names9 = []
for f in classes(Q3, add_3, z3, 3)[2]:
    G = group_of(f, Q3, add_3, z3, 3)
    names9.append("C9" if any(G.order(g) == 9 for g in G.elements) else "C3xC3")
assert sorted(names9) == ["C3xC3", "C9", "C9"]
# the carry cocycle f_a: u^n = a; the lift u = (0, t) of t has u^n = (a, 0)
for m, n in [(3, 3), (6, 4), (2, 4)]:
    Qn, addn, zn = cyclic(n)
    for a in range(m):
        f = {(i, j): (a if i + j >= n else 0) for i in Qn for j in Qn}
        G = group_of(f, Qn, addn, zn, m)
        assert G.power((0, 1), n) == (a, 0)
        ord_a = next(k for k in range(1, m + 1) if (k * a) % m == 0)
        assert G.order((0, 1)) == n * ord_a                          # u has order n * |k|
done(u)

# ================= the theorem on kernel C2, quotient V4 =================
u = "grp.extensions.central-extensions-of-c2-by-v4"
Z2, B2, reps = classes(V4, add2, (0, 0), 2)
assert len(Z2) == 16 and len(B2) == 2 and len(reps) == 8
bilinear = []
for m11, m12, m21, m22 in product(range(2), repeat=4):
    bilinear.append({(x, y): (m11 * x[0] * y[0] + m12 * x[0] * y[1] + m21 * x[1] * y[0]
                              + m22 * x[1] * y[1]) % 2 for x in V4 for y in V4})
assert {key(f) for f in Z2} == {key(b) for b in bilinear}                   # Z^2 = bilinear maps
polar = {(x, y): (x[0] * y[1] + x[1] * y[0]) % 2 for x in V4 for y in V4}
assert {dict(b) == {k: 0 for k in polar} or dict(b) == polar for b in B2} == {True}
assert {key(dict(b)) for b in B2} == {key({k: 0 for k in polar}), key(polar)}
forms = forms_on_f2_2()
normalised_functions = [dict(zip(V4, (0,) + v)) for v in product(range(2), repeat=3)]
assert sorted(key(q) for q in forms.values()) == sorted(key(q) for q in normalised_functions)
assert len({key(q) for q in forms.values()}) == 8
seen_q, tally = set(), {}
expected_name = {}
for (al, be, ga), qf in forms.items():
    ones = sum(qf[x] for x in V4 if x != (0, 0))
    if ga == 0:
        expected_name[key(qf)] = "C2^3" if ones == 0 else "C4xC2"
    else:
        expected_name[key(qf)] = "Q8" if ones == 3 else "D4"
for f in reps:
    G, q, c = q_and_c(f, V4, add2, (0, 0), 2)
    # q well defined on all lifts, c independent of lifts, polar identity
    for x in V4:
        assert {G.power((a, x), 2)[0] for a in range(2)} == {q[x]}
        for y in V4:
            assert {G.comm((a, x), (b, y))[0] for a in range(2) for b in range(2)} == {c[x, y]}
            assert (q[add2(x, y)] - q[x] - q[y]) % 2 == c[x, y]
    # q is the diagonal of f: (0,x)^2 = (f(x,x), 0)
    assert all(q[x] == f[x, x] for x in V4)
    nm = name_order_8(G)
    assert nm == expected_name[key(q)]
    seen_q.add(key(q))
    tally[nm] = tally.get(nm, 0) + 1
assert len(seen_q) == 8                                    # the map class -> q is injective
assert tally == {"C2^3": 1, "C4xC2": 3, "D4": 3, "Q8": 1}
# the class of a bilinear beta corresponds to x -> beta(x, x)
for b in bilinear:
    G = group_of(b, V4, add2, (0, 0), 2)
    assert all(G.power((0, x), 2)[0] == b[x, x] for x in V4)
done(u)

u = "grp.extensions.central-extensions-of-c2-by-v4.proof-squares-of-lifts-form-a-quadratic-form"
for f in reps:
    G, q, c = q_and_c(f, V4, add2, (0, 0), 2)
    for g in G.elements:
        for h in G.elements:
            gh = G.mul(g, h)
            assert G.power(gh, 2) == G.mul(G.comm(h, g), G.mul(G.power(g, 2), G.power(h, 2)))
    # section s(x) = u1^x1 u2^x2 has factor set q1 x1 y1 + c12 x2 y1 + q2 x2 y2
    u1, u2 = (0, E1), (0, E2)
    s = {x: G.mul(G.power(u1, x[0]), G.power(u2, x[1])) for x in V4}
    for x in V4:
        for y in V4:
            fs = G.mul(G.mul(s[x], s[y]), G.inv(s[add2(x, y)]))
            assert fs[1] == (0, 0)
            assert fs[0] == (q[E1] * x[0] * y[0] + c[E1, E2] * x[1] * y[0] + q[E2] * x[1] * y[1]) % 2
# the elements of order 4 in each middle group are the lifts of the x != 0 with q(x) = 1
for f in reps:
    G, q, c = q_and_c(f, V4, add2, (0, 0), 2)
    assert G.count_order(4) == 2 * sum(q[x] for x in V4 if x != (0, 0))
    assert G.exponent() in (2, 4)
assert D4.count_order(4) == 2 and Q8.count_order(4) == 6
done(u)

u = "grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles"
assert 2 ** 9 == 512
assert len(Z2) == 16
# the values on (a,a), (b,b), (a,b), (b,a) determine a cocycle, and every choice occurs
a_, b_, c_ = E1, E2, E12
assert len({(f[a_, a_], f[b_, b_], f[a_, b_], f[b_, a_]) for f in Z2}) == 16
for f in Z2:
    al, be, p, r = f[a_, a_], f[b_, b_], f[a_, b_], f[b_, a_]
    assert f[a_, c_] == (al + p) % 2 and f[c_, b_] == (p + be) % 2
    assert f[b_, c_] == (be + r) % 2 and f[c_, a_] == (al + r) % 2
    assert f[c_, c_] == (al + be + p + r) % 2
# 8 normalised 1-cochains, 4 of them homomorphisms
homs = [cc for cc in product(range(2), repeat=3) if cc[2] == (cc[0] + cc[1]) % 2]
assert len(homs) == 4 and 8 // 4 == len(B2)
# x -> beta(x,x) maps the 16 bilinear maps onto the 8 forms with kernel B^2
diag = {}
for b in bilinear:
    diag.setdefault(key({x: b[x, x] for x in V4}), []).append(key(b))
assert len(diag) == 8 and all(len(v) == 2 for v in diag.values())
assert {key(b) for b in bilinear if all(b[x, x] == 0 for x in V4)} == {key(dict(b)) for b in B2}
# the comparison: kernel C2, quotient C4 has two classes, and both bilinear maps are coboundaries
Q4_, add4_, z4_ = cyclic(4)
Z42, B42, reps42 = classes(Q4_, add4_, z4_, 2)
assert len(reps42) == 2
for mm in range(2):
    bil = {(i, j): (mm * i * j) % 2 for i in Q4_ for j in Q4_}
    assert key(bil) in {key(f) for f in Z42} and key(bil) in {key(dict(b)) for b in B42}
done(u)

# ================= the pairing on concrete groups =================
u = "grp.extensions.commutator-pairing"
# c = f_s(x,y) - f_s(y,x) for every normalised section, for all 8 classes
for f in reps:
    G, q, c = q_and_c(f, V4, add2, (0, 0), 2)
    nz = [x for x in V4 if x != (0, 0)]
    for choice in product(range(2), repeat=3):
        s = {(0, 0): (0, (0, 0))}
        s.update({x: (a, x) for x, a in zip(nz, choice)})
        fs = {(x, y): G.mul(G.mul(s[x], s[y]), G.inv(s[add2(x, y)]))[0] for x in V4 for y in V4}
        assert all((fs[x, y] - fs[y, x]) % 2 == c[x, y] for x in V4 for y in V4)
    abelian = G.is_abelian()
    assert abelian == all(v == 0 for v in c.values()) == all(f[x, y] == f[y, x] for x in V4 for y in V4)
done(u)

# ================= false statements =================
u = "grp.extensions.false-central-with-abelian-quotient-is-abelian"
assert not Q8.is_abelian() and not D4.is_abelian()
assert S3.centre() == frozenset([S3.e]) and len(S3) == 6
done(u)

u = "grp.extensions.false-pairing-determines-class"
quot_d = {}
for g in D4.elements:
    # r -> e1, s -> e2: write g = r^i s^j
    for i in range(4):
        for j in range(2):
            if compose(D4.power(R, i), D4.power(S, j)) == g:
                quot_d[g] = (i % 2, j)
qd, cd = extension_data(D4, D4.centre(), lambda g: quot_d[g])
assert cd == cb and any(v for v in cd.values())                  # same non-zero pairing
assert qd != qb                                                   # different squares
assert qd == {(0, 0): 0, (1, 0): 1, (0, 1): 0, (1, 1): 0}
assert qb == {(0, 0): 0, (1, 0): 1, (0, 1): 1, (1, 1): 1}
assert len(classes(Q2, add_2, z2, 2)[2]) == 2                     # V4 and C4 over C2
done(u)

u = "grp.extensions.false-abelian-by-abelian-central-or-split"
Ki = [ONE, I, NEG(ONE), NEG(I)]
assert quat_mul(quat_mul(J, I), NEG(J)) == NEG(I)                  # j i j^-1 = -i
assert Q8.complements(Ki) == []
for G in (S3, D4):
    for N in G.subgroups():
        if G.is_normal(N) and Group(sorted(N), G.mul, G.e).is_abelian():
            assert N <= G.centre() or G.complements(N)
done(u)

u = "grp.extensions.false-squares-of-lifts-additive"
assert qb[E12] != (qb[E1] + qb[E2]) % 2
assert qd[E12] != (qd[E1] + qd[E2]) % 2
assert (qd[E1], qd[E2], qd[E12]) == (1, 0, 0)                     # D4 with r -> e1, s -> e2
for f in reps:
    G, q, c = q_and_c(f, V4, add2, (0, 0), 2)
    assert len(G) == 8                                              # every such extension has order 8
    additive = all(q[add2(x, y)] == (q[x] + q[y]) % 2 for x in V4 for y in V4)
    assert additive == G.is_abelian()                               # witnesses: the non-abelian ones
done(u)

u = "grp.extensions.false-commutator-of-lifts-without-centrality"
assert D4.comm(S, R) == r2 and D4.comm(S, D4.e) == D4.e and r2 != D4.e
C2xS3_ = Group([(a, p) for a in range(2) for p in S3.elements],
               lambda x, y: ((x[0] + y[0]) % 2, compose(x[1], y[1])), (0, S3.e))
cm = C2xS3_.comm((0, (1, 0, 2)), (0, (2, 1, 0)))
assert cm[0] == 0 and S3.order(cm[1]) == 3
# with the central kernel C2 x e, the commutator depends only on the images in S3
assert all(C2xS3_.comm(g, h) == C2xS3_.comm((0, g[1]), (0, h[1]))
           for g in C2xS3_.elements for h in C2xS3_.elements)
# [g, h b] = [g, h] . h (g b g^-1 b^-1) h^-1 for every g, h in D4 and b in the kernel <r>
Rk = D4.closure([R])
for g in D4.elements:
    for h in D4.elements:
        for b in Rk:
            extra = D4.mul(D4.mul(h, D4.comm(g, b)), D4.inv(h))
            assert D4.comm(g, D4.mul(h, b)) == D4.mul(D4.comm(g, h), extra)
            assert (extra == D4.e) == (D4.mul(g, b) == D4.mul(b, g))
assert D4.comm(S, R) == r2                                         # the extra factor in the witness
done(u)

# ================= exercises =================
u = "x.grp.extensions.central-extensions.02"
Z, B, reps32 = classes(Q2, add_2, z2, 3)                          # kernel C3, quotient C2
assert len(Z) == 3 and len(B) == 3 and len(reps32) == 1
C2xS3 = Group([(a, p) for a in range(2) for p in S3.elements],
              lambda x, y: ((x[0] + y[0]) % 2, compose(x[1], y[1])), (0, S3.e))
Zc = [(0, S3.e), (1, S3.e)]
assert frozenset(Zc) <= C2xS3.centre() and not C2xS3.is_abelian()
assert any(len(k) == 6 for k in C2xS3.complements(Zc))
done(u)

# Exercise 8, the contrast without centrality: S3 x C2 over A3 x 0
A3 = [p for p in S3.elements if S3.order(p) in (1, 3)]
N8 = [(0, p) for p in A3]
assert not frozenset(N8) <= C2xS3.centre()
g8, h8 = (0, (1, 0, 2)), (1, S3.e)
assert C2xS3.power(g8, 2) == C2xS3.e and C2xS3.power(h8, 2) == C2xS3.e
assert C2xS3.power(C2xS3.mul(g8, h8), 2) == C2xS3.e
cos = lambda g: (S3.order(g[1]) == 2, g[0])                    # the quotient by A3 x 0, as F_2^2
assert {cos(x) for x in C2xS3.elements} == {(False, 0), (True, 0), (False, 1), (True, 1)}
assert cos(g8) == (True, 0) and cos(h8) == (False, 1)
print("ok x.grp.extensions.central-extensions.08 (the contrast only)")

u = "x.grp.extensions.central-extensions.03"
for p in (2, 3, 5):
    def hmul(g, h, p=p):
        a, b, c = g
        a2, b2, c2 = h
        return ((a + a2) % p, (b + b2) % p, (c + c2 + a * b2) % p)
    H = Group([(a, b, c) for a in range(p) for b in range(p) for c in range(p)], hmul, (0, 0, 0))
    assert H.centre() == frozenset((0, 0, c) for c in range(p))
    for g in H.elements:
        for h in H.elements:
            assert H.comm(g, h) == (0, 0, (g[0] * h[1] - h[0] * g[1]) % p)
done(u)

u = "x.grp.extensions.central-extensions.04"
assert qd == forms[(1, 0, 1)]                                     # r -> e1, s -> e2: x1 + x1 x2
swap = lambda x: (x[1], x[0])
qd2, _ = extension_data(D4, D4.centre(), lambda g: swap(quot_d[g]))          # r -> e2, s -> e1
assert qd2 == forms[(0, 1, 1)]
# r -> e1 + e2, s -> e1: the coset of r^i s^j goes to i(e1 + e2) + j e1
mix = lambda x: ((x[0] + x[1]) % 2, x[0])
qd3, _ = extension_data(D4, D4.centre(), lambda g: mix(quot_d[g]))
assert qd3 == forms[(0, 0, 1)]
assert qb == forms[(1, 1, 1)]
done(u)

u = "x.grp.extensions.central-extensions.05"
assert sorted({(4 * a) % 6 for a in range(6)}) == [0, 2, 4]          # 4 C6 = 2 C6, index 2
Q4, add_4, z4 = cyclic(4)
for a, expect_cyclic in [(0, False), (1, True), (3, True), (5, True), (2, False), (4, False)]:
    f = {(i, j): (a if i + j >= 4 else 0) for i in Q4 for j in Q4}
    G = group_of(f, Q4, add_4, z4, 6)
    assert len(G) == 24 and G.is_abelian()
    assert (max(G.order(g) for g in G.elements) == 24) == expect_cyclic
    if not expect_cyclic:
        assert max(G.order(g) for g in G.elements) == 12
done(u)

u = "x.grp.extensions.central-extensions.06"
def m3(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)
SL = Group([M for M in product(range(3), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 3 == 1],
           m3, (1, 0, 0, 1))
assert len(SL) == 24
assert SL.centre() == frozenset([(1, 0, 0, 1), (2, 0, 0, 2)])
assert [g for g in SL.elements if SL.order(g) == 2] == [(2, 0, 0, 2)]
lines = [(1, 0), (1, 1), (1, 2), (0, 1)]
def norm(v):
    x, y = v[0] % 3, v[1] % 3
    if x:
        inv = 1 if x == 1 else 2
        return (1, (y * inv) % 3)
    return (0, 1)
def act(M):
    return tuple(lines.index(norm((M[0] * v[0] + M[1] * v[1], M[2] * v[0] + M[3] * v[1]))) for v in lines)
def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = p[j], length + 1
        s *= (-1) ** (length - 1)
    return s
images = {act(M) for M in SL.elements}
assert len(images) == 12 and all(sign(p) == 1 for p in images)
assert {M for M in SL.elements if act(M) == (0, 1, 2, 3)} == SL.centre()
A4 = perm_group([(1, 2, 0, 3), (1, 0, 3, 2)], 4)
assert set(A4.elements) == images and A4.count_order(2) == 3
assert {(6 * a) % 5 for a in range(5)} == set(range(5))            # 6 C5 = C5
H3mul = lambda g, h: ((g[0] + h[0]) % 3, (g[1] + h[1]) % 3, (g[2] + h[2] + g[0] * h[1]) % 3)
H3 = Group([t for t in product(range(3), repeat=3)], H3mul, (0, 0, 0))
assert H3.exponent() == 3 and not H3.is_abelian()
assert H3.complements(H3.centre()) == []
done(u)

u = "x.grp.extensions.central-extensions.07"
dmul = lambda g, h: ((g[0] + (-1) ** g[1] * h[0]) % 3, (g[1] + h[1]) % 4)
Dic3 = Group([(i, j) for i in range(3) for j in range(4)], dmul, (0, 0))
assert len(Dic3) == 12 and Dic3.centre() == frozenset([(0, 0), (0, 2)])
assert [g for g in Dic3.elements if Dic3.order(g) == 2] == [(0, 2)]
assert Dic3.complements([(0, 0), (0, 2)]) == []
# the quotient by the centre is non-abelian of order 6, so S3
Zd = Dic3.centre()
assert any(Dic3.comm(g, h) not in Zd for g in Dic3.elements for h in Dic3.elements)
assert Dic3.mul((0, 1), (1, 0)) == Dic3.mul((2, 0), (0, 1))          # x a = a^-1 x
done(u)

u = "x.grp.extensions.central-extensions.15"
# p = 3: H^2(C3 x C3, C3) has 27 elements, told apart by the pairing and the cube of lifts
p = 3
Qp = [(a, b) for a in range(p) for b in range(p)]
addp = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
nzp = [x for x in Qp if x != (0, 0)]
idx = {(x, y): i for i, (x, y) in enumerate((x, y) for x in nzp for y in nzp)}
nv = len(idx)
rows = []
for x in nzp:
    for y in nzp:
        for z in nzp:
            row = [0] * nv
            for (aa, bb), sgn in (((y, z), 1), ((x, addp(y, z)), 1), ((x, y), -1), ((addp(x, y), z), -1)):
                if aa != (0, 0) and bb != (0, 0):
                    row[idx[aa, bb]] = (row[idx[aa, bb]] + sgn) % p
            rows.append(row)


def nullspace_mod(rows, n, p):
    rows = [r[:] for r in rows]
    pivots, rk = [], 0
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                t = rows[i][col]
                rows[i] = [(a - t * b) % p for a, b in zip(rows[i], rows[rk])]
        pivots.append(col)
        rk += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for r, pc in enumerate(pivots):
            v[pc] = (-rows[r][fc]) % p
        basis.append(v)
    return basis


basis = nullspace_mod(rows, nv, p)
assert len(basis) == 9                                              # |Z^2| = 3^9
def as_f(v):
    f = {(x, y): 0 for x in Qp for y in Qp}
    for (x, y), i in idx.items():
        f[x, y] = v[i]
    return f
e1p, e2p = (1, 0), (0, 1)
def invariants(f):
    c12 = (f[e1p, e2p] - f[e2p, e1p]) % p
    P = {x: (f[x, x] + f[addp(x, x), x]) % p for x in Qp}          # (0,x)^3 = (P(x), 0)
    return c12, P
count, rep_of = {}, {}
for coeffs in product(range(p), repeat=9):
    v = [sum(cf * b[i] for cf, b in zip(coeffs, basis)) % p for i in range(nv)]
    f = as_f(v)
    c12, P = invariants(f)
    assert all(P[addp(x, y)] == (P[x] + P[y]) % p for x in Qp for y in Qp)   # P is a homomorphism
    k = (c12, P[e1p], P[e2p])
    count[k] = count.get(k, 0) + 1
    rep_of.setdefault(k, f)
assert len(count) == 27 and set(count.values()) == {729}
Bp = set()
for vals in product(range(p), repeat=len(nzp)):
    cc = {(0, 0): 0}
    cc.update(zip(nzp, vals))
    df = {(x, y): (cc[x] + cc[y] - cc[addp(x, y)]) % p for x in Qp for y in Qp}
    assert invariants(df)[0] == 0 and all(v == 0 for v in invariants(df)[1].values())
    Bp.add(key(df))
assert len(Bp) == 729                                               # so the 27 invariant values are the 27 classes
types = {}
for k, f in rep_of.items():
    G = group_of(f, Qp, addp, (0, 0), p)
    assert len(G) == 27 and G.exponent() in (3, 9)
    t = (G.is_abelian(), G.exponent())
    assert t == (k[0] == 0, 3 if (k[1], k[2]) == (0, 0) else 9)
    types[t] = types.get(t, 0) + 1
assert types == {(True, 3): 1, (True, 9): 8, (False, 3): 2, (False, 9): 16}
assert 1 + (p * p - 1) + (p - 1) + (p - 1) * (p * p - 1) == p ** 3
# part (d), remark: GL_2(F_3) x F_3^* acting on the invariants (c12, P(e1), P(e2)) has 4 orbits
GL = [M for M in product(range(p), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % p]
def move(M, lam, k):
    c12, P1, P2 = k
    a, b, cc, d = M                       # columns: e1 -> (a, cc), e2 -> (b, d); pull back along M
    det = (a * d - b * cc) % p
    return ((lam * det * c12) % p, (lam * (a * P1 + cc * P2)) % p, (lam * (b * P1 + d * P2)) % p)
orbits, left = [], set(count)
while left:
    k0 = left.pop()
    orb = {move(M, lam, k0) for M in GL for lam in (1, 2)}
    left -= orb
    orbits.append(orb)
assert sorted(len(o) for o in orbits) == [1, 2, 8, 16]
# part (d), p = 2: still 8 = 2 * 4 classes, but q is not additive and determines c; the counts change
assert len(reps) == 8 == 2 * 4
pairs2, mids2 = set(), {}
for f in reps:
    G, q, c = q_and_c(f, V4, add2, (0, 0), 2)
    pairs2.add((key(c), key(q)))
    nz = any(c[x, y] for x in V4 for y in V4)
    assert nz == (not all(q[add2(x, y)] == (q[x] + q[y]) % 2 for x in V4 for y in V4))
    assert not (nz and all(q[x] == 0 for x in V4))                   # c != 0 forces q != 0
    n8 = name_order_8(G)
    mids2[n8] = mids2.get(n8, 0) + 1
assert len(pairs2) == 8 and len({k[1] for k in pairs2}) == 8      # the form alone sorts them
homs2 = {key({x: (a1 * x[0] + a2 * x[1]) % 2 for x in V4}) for a1 in range(2) for a2 in range(2)}
zero_c = [k for k in pairs2 if not any(v for _, v in k[0])]
assert len(zero_c) == 4 and {k[1] for k in zero_c} == homs2      # c = 0: the pairs (0, P), P in Hom
assert all(k[1] not in homs2 for k in pairs2 if k not in zero_c)  # c != 0: q is not a homomorphism
assert mids2 == {'C2^3': 1, 'C4xC2': 3, 'D4': 3, 'Q8': 1}
q2 = 2
assert [1, q2 * q2 - 1, q2 - 1, (q2 - 1) * (q2 * q2 - 1)] == [1, 3, 1, 3]
done(u)

# instances only (these exercises are proofs; the script checks examples of their claims)
u = "x.grp.extensions.central-extensions.12 and .13 (instances)"
for G in (D4, Q8, H3):
    Zg = G.centre()
    Dg = G.derived_subgroup()
    assert Dg == Zg and len(Dg) in (2, 3)
done(u)

u = "x.grp.extensions.central-extensions.14 (instance V4, C2)"
abelian_classes = [f for f in reps if all(f[x, y] == f[y, x] for x in V4 for y in V4)]
assert len(abelian_classes) == 4
pairings = {key({(x, y): (f[x, y] - f[y, x]) % 2 for x in V4 for y in V4}) for f in reps}
assert len(pairings) == 2
done(u)
