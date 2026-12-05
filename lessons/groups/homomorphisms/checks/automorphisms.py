"""Checks of the concrete claims in 09-automorphisms.md.

Run from anywhere: python3 checks/automorphisms.py
Plain Python, no dependencies. Every group is finite and given by a list of elements, a product
and an identity; automorphisms are found by brute force over the images of a generating set and
then checked on every pair of elements. Permutations of 1..n are tuples p with p[i - 1] = p(i),
composed right to left as in the lesson: compose(p, q)(i) = p(q(i)).
"""
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# --- finite groups ---------------------------------------------------------------------------

class Group:
    def __init__(self, elements, mul, e, name=""):
        self.el = list(elements)
        self.mul = mul
        self.e = e
        self.name = name
        self.inv = {x: next(y for y in self.el if mul(x, y) == e) for x in self.el}

    def order_of(self, g):
        k, x = 1, g
        while x != self.e:
            x = self.mul(x, g)
            k += 1
        return k

    def pw(self, g, k):
        x = self.e
        if k < 0:
            g, k = self.inv[g], -k
        for _ in range(k):
            x = self.mul(x, g)
        return x

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv[g])

    def centre(self):
        return [z for z in self.el if all(self.mul(z, x) == self.mul(x, z) for x in self.el)]

    def is_abelian(self):
        return len(self.centre()) == len(self.el)

    def classes(self):
        seen, out = set(), []
        for x in self.el:
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in self.el)
                seen |= c
                out.append(c)
        return out


def as_map(G, f):
    return tuple(f[x] for x in G.el)


def is_hom(G, H, f):
    return all(f[G.mul(x, y)] == H.mul(f[x], f[y]) for x in G.el for y in G.el)


def extend(G, gens, imgs, H):
    """The map defined on words in gens, or None if it is not well defined."""
    phi = {G.e: H.e}
    frontier = [G.e]
    while frontier:
        new = []
        for x in frontier:
            for g, h in zip(gens, imgs):
                y, v = G.mul(x, g), H.mul(phi[x], h)
                if y in phi:
                    if phi[y] != v:
                        return None
                else:
                    phi[y] = v
                    new.append(y)
        frontier = new
    return phi if len(phi) == len(G.el) else None


def automorphisms(G, gens):
    out = set()
    for imgs in product(G.el, repeat=len(gens)):
        f = extend(G, gens, imgs, G)
        if f is not None and len(set(f.values())) == len(G.el) and is_hom(G, G, f):
            out.add(as_map(G, f))
    return out


def endomorphisms(G, gens):
    out = set()
    for imgs in product(G.el, repeat=len(gens)):
        f = extend(G, gens, imgs, G)
        if f is not None and is_hom(G, G, f):
            out.add(as_map(G, f))
    return out


def tomap(G, t):
    return dict(zip(G.el, t))


def comp(G, s, t):
    """s after t, as tuples indexed like G.el."""
    ms, mt = tomap(G, s), tomap(G, t)
    return tuple(ms[mt[x]] for x in G.el)


def inner(G):
    return {tuple(G.conj(g, x) for x in G.el) for g in G.el}


def ident_map(G):
    return tuple(G.el)


def aut_group(G, A):
    """Aut(G) as a Group whose elements are the tuples, product composition."""
    return Group(A, lambda s, t: comp(G, s, t), ident_map(G), "Aut")


def quotient_is_abelian(G, A, N):
    """Is A/N abelian, for N normal in A (A, N sets of tuples)?"""
    for s in A:
        for t in A:
            st, ts = comp(G, s, t), comp(G, t, s)
            # st N = ts N  iff  (ts)^{-1} st in N
            m = tomap(G, ts)
            ts_inv = {v: k for k, v in m.items()}
            st_m = tomap(G, st)
            x = tuple(ts_inv[st_m[y]] for y in G.el)
            if x not in N:
                return False
    return True


# --- the groups ------------------------------------------------------------------------------

def perm(n, *cycles):
    img = list(range(1, n + 1))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            img[a - 1] = b
    return tuple(img)


def compose(p, q):
    return tuple(p[q[i] - 1] for i in range(len(q)))


def S3():
    return Group(list(permutations((1, 2, 3))), compose, (1, 2, 3), "S3")


def cyclic(n):
    return Group(list(range(n)), lambda a, b: (a + b) % n, 0, f"C{n}")


def V4():
    return Group([(0, 0), (1, 0), (0, 1), (1, 1)],
                 lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2), (0, 0), "V4")


def C4xC2():
    return Group([(a, b) for a in range(4) for b in range(2)],
                 lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2), (0, 0), "C4xC2")


def C2xC3():
    return Group([(a, b) for a in range(2) for b in range(3)],
                 lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 3), (0, 0), "C2xC3")


def dihedral(n):
    """D_n of order 2n; (k, eps) stands for r^k s^eps, and s r s^-1 = r^-1."""
    def mul(x, y):
        a, e1 = x
        b, e2 = y
        return ((a + (b if e1 == 0 else -b)) % n, (e1 + e2) % 2)
    return Group([(k, e) for e in range(2) for k in range(n)], mul, (0, 0), f"D{n}")


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, I, J, K = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)


def neg(x):
    return tuple(-t for t in x)


def Q8():
    els = [ONE, neg(ONE), I, neg(I), J, neg(J), K, neg(K)]
    return Group(els, qmul, ONE, "Q8")


def heisenberg3():
    def mul(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3)
    return Group([(a, b, c) for a in range(3) for b in range(3) for c in range(3)], mul, (0, 0, 0), "H3")


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


# --- pair ------------------------------------------------------------------------------------

G = S3()
t12, t13, t23 = perm(3, (1, 2)), perm(3, (1, 3)), perm(3, (2, 3))
u = perm(3, (1, 2, 3))
T = [t12, t13, t23]
assert sorted(x for x in G.el if G.order_of(x) == 2) == sorted(T)
conj_on_T = {g: tuple(G.conj(g, t) for t in T) for g in G.el}
assert len(set(conj_on_T.values())) == 6                       # six different effects on T
assert all(sorted(v) == sorted(T) for v in conj_on_T.values())  # each a permutation of T
assert len(inner(G)) == 6
AS3 = automorphisms(G, [t12, u])
assert AS3 == inner(G) and len(AS3) == 6
# relabelling: c_sigma((a b)) = (sigma(a) sigma(b))
for s in G.el:
    for (a, b) in [(1, 2), (1, 3), (2, 3)]:
        assert G.conj(s, perm(3, (a, b))) == perm(3, (s[a - 1], s[b - 1]))
assert G.conj(u, t12) == t23 and G.conj(perm(3, (1, 3, 2)), t12) == t13
V = V4()
assert inner(V) == {ident_map(V)}
AV = automorphisms(V, [(1, 0), (0, 1)])
assert len(AV) == 6
nonid = [x for x in V.el if x != V.e]
for p in permutations(nonid):
    f = dict(zip(nonid, p))
    f[V.e] = V.e
    assert as_map(V, f) in AV
done("grp.homs.pair-s3-and-v4")

# --- statements ------------------------------------------------------------------------------

def check_conjugation(Gr):
    for g in Gr.el:
        c = {x: Gr.conj(g, x) for x in Gr.el}
        assert is_hom(Gr, Gr, c) and len(set(c.values())) == len(Gr.el)
        for h in Gr.el:
            # c_g c_h = c_gh
            assert all(Gr.conj(g, Gr.conj(h, x)) == Gr.conj(Gr.mul(g, h), x) for x in Gr.el)
    kernel = [g for g in Gr.el if all(Gr.conj(g, x) == x for x in Gr.el)]
    assert sorted(kernel) == sorted(Gr.centre())


for Gr in (S3(), dihedral(4), Q8(), dihedral(5), V4()):
    check_conjugation(Gr)
done("grp.homs.conjugation-automorphism (instances: S3, D4, Q8, D5, V4)")


def check_inner_normal(Gr, A):
    Inn = inner(Gr)
    assert Inn <= A
    for f in A:
        fm = tomap(Gr, f)
        finv = {v: k for k, v in fm.items()}
        for a in Gr.el:
            lhs = tuple(fm[Gr.conj(a, finv[x])] for x in Gr.el)
            rhs = tuple(Gr.conj(fm[a], x) for x in Gr.el)
            assert lhs == rhs                                   # f c_a f^-1 = c_f(a)
    assert len(Inn) * len(Gr.centre()) == len(Gr.el)           # |G/Z(G)| = |Inn(G)|


D4 = dihedral(4)
r, s = (1, 0), (0, 1)
AD4 = automorphisms(D4, [r, s])
QQ = Q8()
AQ8 = automorphisms(QQ, [I, J])
D5 = dihedral(5)
AD5 = automorphisms(D5, [(1, 0), (0, 1)])
for Gr, A in ((S3(), AS3), (D4, AD4), (QQ, AQ8), (D5, AD5), (V, AV)):
    check_inner_normal(Gr, A)
done("grp.homs.inner-automorphisms (instances: S3, D4, Q8, D5, V4)")

# Inn(G) cyclic only if trivial: in each test group Inn is trivial or non-cyclic
for Gr in (S3(), D4, QQ, D5, V, cyclic(6), heisenberg3()):
    Inn = inner(Gr)
    IG = aut_group(Gr, Inn)
    maxord = max(IG.order_of(x) for x in IG.el)
    assert len(Inn) == 1 or maxord < len(Inn)
    assert (len(Inn) == 1) == Gr.is_abelian()
done("grp.homs.inn-not-cyclic (instances)")

for Gr in (S3(), D4, QQ, cyclic(5), V, C4xC2(), heisenberg3()):
    inv = {x: Gr.inv[x] for x in Gr.el}
    sq = {x: Gr.mul(x, x) for x in Gr.el}
    assert is_hom(Gr, Gr, inv) == Gr.is_abelian()
    assert is_hom(Gr, Gr, sq) == Gr.is_abelian()
done("grp.homs.inversion-automorphism (instances)")

# Aut(V4): every permutation of the three non-identity elements is an automorphism, each automorphism
# comes from exactly one, restriction is a homomorphism onto Sym{a,b,c}; Aut(V4) non-abelian of order 6;
# Inn(V4) trivial; and the GL_2(F_2) count 3 * 2 of ordered bases
restrV = {t: tuple(tomap(V, t)[x] for x in nonid) for t in AV}
assert len(set(restrV.values())) == 6 == len(AV)
assert set(restrV.values()) == set(permutations(nonid))
for s1 in AV:
    for s2 in AV:
        m1 = dict(zip(nonid, restrV[s1]))
        assert restrV[comp(V, s1, s2)] == tuple(m1[y] for y in restrV[s2])
assert not aut_group(V, AV).is_abelian() and inner(V) == {ident_map(V)}
bases = [(x, y) for x in nonid for y in nonid if x != y]
assert len(bases) == 6
done("grp.homs.aut-of-v4")

# Aut(S3): restriction to T is injective, and generator images 2 * 3
restr = {f: tuple(tomap(G, f)[t] for t in T) for f in AS3}
assert len(set(restr.values())) == 6
assert len([x for x in G.el if G.order_of(x) == 3]) == 2
assert sorted(G.centre()) == [G.e]
done("grp.homs.aut-of-s3")


def fpf_check(Gr, f):
    vals = [Gr.mul(Gr.inv[a], f[a]) for a in Gr.el]
    return len(set(vals)) == len(Gr.el)


# fixed-point-free automorphisms: every one found in the test groups makes a -> a^-1 f(a) a bijection;
# and the number of values of a -> a^-1 f(a) is the index of the fixed subgroup for every automorphism
for Gr, A in ((V, AV), (G, AS3), (D4, AD4), (QQ, AQ8), (D5, AD5), (cyclic(5), automorphisms(cyclic(5), [1])),
              (cyclic(7), automorphisms(cyclic(7), [1]))):
    for t in A:
        f = tomap(Gr, t)
        fixed = [a for a in Gr.el if f[a] == a]
        vals = {Gr.mul(Gr.inv[a], f[a]) for a in Gr.el}
        assert len(vals) * len(fixed) == len(Gr.el)
        if len(fixed) == 1:
            assert fpf_check(Gr, f)
            if all(f[f[x]] == x for x in Gr.el):
                assert all(f[x] == Gr.inv[x] for x in Gr.el) and Gr.is_abelian() and len(Gr.el) % 2 == 1
done("grp.homs.fixed-point-free-automorphism (instances)")

# automorphisms permute classes and elements of each order; inner ones fix every class
for Gr, A in ((G, AS3), (D4, AD4), (QQ, AQ8), (D5, AD5)):
    cls = Gr.classes()
    for t in A:
        f = tomap(Gr, t)
        assert all(Gr.order_of(f[x]) == Gr.order_of(x) for x in Gr.el)
        assert {frozenset(f[x] for x in c) for c in cls} == set(cls)
        assert set(f[z] for z in Gr.centre()) == set(Gr.centre())
    for t in inner(Gr):
        f = tomap(Gr, t)
        assert all(frozenset(f[x] for x in c) == c for c in cls)
done("grp.homs.automorphisms-permute-classes (instances)")

# --- examples --------------------------------------------------------------------------------

def rs(k, e=0):
    return (k % 4, e)


# Aut(D4)
assert len(AD4) == 8 and len(inner(D4)) == 4
assert sorted(x for x in D4.el if D4.order_of(x) == 4) == sorted([rs(1), rs(3)])
assert sorted(D4.centre()) == sorted([rs(0), rs(2)])
tau = {x: (( x[0] + x[1]) % 4, x[1]) for x in D4.el}   # r^a s^eps -> r^(a+eps) s^eps
assert tau[r] == r and tau[s] == rs(1, 1)
assert is_hom(D4, D4, tau) and as_map(D4, tau) in AD4 and as_map(D4, tau) not in inner(D4)
clsD4 = set(D4.classes())
assert clsD4 == {frozenset([rs(0)]), frozenset([rs(2)]), frozenset([rs(1), rs(3)]),
                 frozenset([rs(0, 1), rs(2, 1)]), frozenset([rs(1, 1), rs(3, 1)])}
assert tau[rs(0, 1)] == rs(1, 1) and tau[rs(2, 1)] == rs(3, 1)
# upper bound: images of r among r, r^3; images of s among the four reflections
for t in AD4:
    f = tomap(D4, t)
    assert f[r] in (rs(1), rs(3)) and f[s][1] == 1
assert len(AD4) // len(inner(D4)) == 2
# tau^2 sends r -> r, s -> r^2 s, and equals c_r
tau2 = {x: tau[tau[x]] for x in D4.el}
assert tau2[s] == rs(2, 1) and tau2[r] == r
assert as_map(D4, tau2) == tuple(D4.conj(r, x) for x in D4.el)
done("grp.homs.eg-aut-of-d4")

# table of Aut, Inn, Out
table = {
    "C2": (automorphisms(cyclic(2), [1]), cyclic(2), (1, 1, 1)),
    "C3": (automorphisms(cyclic(3), [1]), cyclic(3), (2, 1, 2)),
    "C4": (automorphisms(cyclic(4), [1]), cyclic(4), (2, 1, 2)),
    "V4": (AV, V, (6, 1, 6)),
    "C5": (automorphisms(cyclic(5), [1]), cyclic(5), (4, 1, 4)),
    "C6": (automorphisms(cyclic(6), [1]), cyclic(6), (2, 1, 2)),
    "S3": (AS3, G, (6, 6, 1)),
    "D4": (AD4, D4, (8, 4, 2)),
    "Q8": (AQ8, QQ, (24, 4, 6)),
    "D5": (AD5, D5, (20, 10, 2)),
}
for name, (A, Gr, (a, i, o)) in table.items():
    assert len(A) == a and len(inner(Gr)) == i and a // i == o and a % i == 0, name
# cyclic rows: |Aut(C_n)| is the number of elements of order n, namely g^k for the k listed
for n, ks in ((2, [1]), (3, [1, 2]), (4, [1, 3]), (5, [1, 2, 3, 4]), (6, [1, 5])):
    Cn = cyclic(n)
    assert sorted(x for x in Cn.el if Cn.order_of(x) == n) == ks
    assert {as_map(Cn, {x: (k * x) % n for x in Cn.el}) for k in ks} == automorphisms(Cn, [1])
# Out trivial exactly for C2 and S3 in the table
assert sorted(nm for nm, (_, _, (a, i, o)) in table.items() if o == 1) == ["C2", "S3"]
# Out(V4), Out(Q8) are not abelian; Aut(V4) is not abelian
assert not aut_group(V, AV).is_abelian()
assert not quotient_is_abelian(QQ, AQ8, inner(QQ))
done("grp.homs.eg-out-small-groups")

# fixed-point-free examples: V4 with a -> b -> c -> a, and inversion on C5
a_, b_, c_ = (1, 0), (0, 1), (1, 1)
f3 = {V.e: V.e, a_: b_, b_: c_, c_: a_}
assert as_map(V, f3) in AV
assert {x: V.mul(V.inv[x], f3[x]) for x in V.el} == {V.e: V.e, a_: c_, b_: a_, c_: b_}
C5 = cyclic(5)
inv5 = {x: (-x) % 5 for x in C5.el}
assert [x for x in C5.el if inv5[x] == x] == [0] and fpf_check(C5, inv5)
done("grp.homs.eg-fixed-point-free")

# --- false statements ------------------------------------------------------------------------

C3 = cyclic(3)
assert inner(C3) == {(0, 1, 2)} and (0, 2, 1) in automorphisms(C3, [1])
done("grp.homs.false-every-automorphism-inner")

f_ab = {V.e: V.e, a_: b_, b_: a_, c_: c_}
f_ac = {V.e: V.e, a_: c_, c_: a_, b_: b_}
assert as_map(V, f_ab) in AV and as_map(V, f_ac) in AV
assert comp(V, as_map(V, f_ab), as_map(V, f_ac)) != comp(V, as_map(V, f_ac), as_map(V, f_ab))
# the power maps of V4 are only id (k odd) and x -> e (k even); five automorphisms are not power maps
powV = {as_map(V, {x: V.pw(x, k) for x in V.el}) for k in range(1, 9)}
assert powV == {ident_map(V), as_map(V, {x: V.e for x in V.el})}
assert len([t for t in AV if t not in powV]) == 5
done("grp.homs.false-aut-of-abelian-is-abelian")

for n in (3, 4, 6):
    assert len(automorphisms(cyclic(n), [1])) == 2
assert len(AV) == 6 and len(AS3) == 6
assert not aut_group(V, AV).is_abelian() and not G.is_abelian()
done("grp.homs.false-same-aut-same-group")

W = [rs(0), rs(2), rs(0, 1), rs(2, 1)]                      # e, r^2, s, r^2 s
assert all(D4.mul(x, y) in W for x in W for y in W)
assert all(D4.order_of(x) <= 2 for x in W)
assert rs(2) in D4.centre() and rs(0, 1) not in D4.centre()
for t in AD4:
    assert tomap(D4, t)[rs(2)] == rs(2)                         # r^2 is fixed by every automorphism
done("grp.homs.false-automorphism-extends")

# Z: a -> -2a misses 1 (instances on a window)
assert all(-2 * a != 1 for a in range(-1000, 1001))
done("grp.homs.false-fixed-point-free-infinite")

assert all(f3[f3[f3[x]]] == x for x in V.el) and any(f3[f3[x]] != x for x in V.el)
assert any(f3[x] != V.inv[x] for x in V.el) and len(V.el) % 2 == 0
done("grp.homs.false-fixed-point-free-any-order")

assert len(automorphisms(cyclic(2), [1])) == 1 and len(AV) == 6
done("grp.homs.false-aut-of-product")

assert D5.centre() == [D5.e] and len(AD5) == 20 and len(inner(D5)) == 10
done("grp.homs.false-centreless-means-complete")

A3 = automorphisms(C3, [1])
assert len(A3) == 2
assert len(AD4) // len(inner(D4)) == 2
assert G.centre() == [G.e] and len(AS3) == 6 == len(G.el)   # Aut(S3) has the order of S3/Z(S3)
assert all(len(C3.el) % m == 0 for m in (1, 3)) and len(C3.el) % 2 != 0   # 2 does not divide |C3|
done("grp.homs.false-aut-not-cyclic")

# --- exercises -------------------------------------------------------------------------------

# 01: Inn(Q8)
mI, mJ, mK, m1 = neg(I), neg(J), neg(K), neg(ONE)
cI = {x: QQ.conj(I, x) for x in QQ.el}
cJ = {x: QQ.conj(J, x) for x in QQ.el}
cK = {x: QQ.conj(K, x) for x in QQ.el}
assert cI[J] == mJ and cI[K] == mK and cI[I] == I
assert cJ[I] == mI and cJ[K] == mK and cK[I] == mI and cK[J] == mJ
assert all(QQ.conj(neg(x), y) == QQ.conj(x, y) for x in QQ.el for y in QQ.el)
assert sorted(QQ.centre()) == sorted([ONE, m1])
InnQ = inner(QQ)
assert len(InnQ) == 4 and all(aut_group(QQ, InnQ).order_of(x) <= 2 for x in InnQ)
done("x.grp.homs.automorphisms.01")

# 02
assert all(len(inner(cyclic(n))) == 1 for n in range(1, 8))
assert len(automorphisms(C3, [1])) == 2
assert len(inner(D4)) == 4
cg = {x: G.conj(t12, x) for x in G.el}
assert cg[t12] == t12 and cg[t13] == t23
assert {t for t in AS3 if tomap(G, t)[t12] == t12} == {ident_map(G), as_map(G, cg)}   # (d)
assert len(inner(QQ)) == 4 and not D4.is_abelian() and not QQ.is_abelian()               # (c) attained
done("x.grp.homs.automorphisms.02 (concrete parts: witnesses in (b), (c), (d); (a) on C_1 to C_7 only)")

# 04: Aut(C4 x C2)
H = C4xC2()
AH = automorphisms(H, [(1, 0), (0, 1)])
assert len(AH) == 8
assert sorted(x for x in H.el if H.order_of(x) == 4) == sorted([(1, 0), (3, 0), (1, 1), (3, 1)])
assert sorted(x for x in H.el if H.order_of(x) == 2) == sorted([(2, 0), (0, 1), (2, 1)])
for t in AH:
    f = tomap(H, t)
    assert f[(2, 0)] == (2, 0) and f[(0, 1)] in ((0, 1), (2, 1))
alpha = {x: ((x[0]) % 4, (x[0] + x[1]) % 2) for x in H.el}           # (1,0)->(1,1), (0,1)->(0,1)
beta = {x: ((x[0] + 2 * x[1]) % 4, x[1]) for x in H.el}              # (1,0)->(1,0), (0,1)->(2,1)
assert alpha[(1, 0)] == (1, 1) and alpha[(0, 1)] == (0, 1)
assert beta[(1, 0)] == (1, 0) and beta[(0, 1)] == (2, 1)
assert is_hom(H, H, alpha) and is_hom(H, H, beta)
assert alpha[beta[(1, 0)]] == (1, 1) and beta[alpha[(1, 0)]] == (3, 1)
AHg = aut_group(H, AH)
assert not AHg.is_abelian()
assert sorted(AHg.order_of(x) for x in AHg.el) == sorted(D4.order_of(x) for x in D4.el)
fixed_by_all = sorted(x for x in H.el if all(tomap(H, t)[x] == x for t in AH))
assert fixed_by_all == [(0, 0), (2, 0)]
times3 = {x: ((3 * x[0]) % 4, x[1]) for x in H.el}
assert as_map(H, times3) in AH
for x in H.el:
    if x not in fixed_by_all:
        assert any(m[x] != x for m in (alpha, beta, times3))
done("x.grp.homs.automorphisms.04")

# 05: D5 -- the concrete parts (the wrong step is a find-flaw answer, not asserted)
D5e = D5.e
r5, s5 = (1, 0), (0, 1)
assert D5.centre() == [D5e] and len(inner(D5)) == 10                     # step 1
assert sorted(x for x in D5.el if D5.order_of(x) == 2) == [(a, 1) for a in range(5)]   # step 3
assert sorted(x for x in D5.el if D5.order_of(x) == 5) == [(a, 0) for a in range(1, 5)]
clsD5 = D5.classes()
cls_r = next(c for c in clsD5 if r5 in c)
assert cls_r == frozenset([(1, 0), (4, 0)])
assert frozenset([(2, 0), (3, 0)]) in clsD5
w5 = {(a, e): ((2 * a) % 5, e) for (a, e) in D5.el}                       # r^a s^e -> r^2a s^e
assert is_hom(D5, D5, w5) and as_map(D5, w5) in AD5 and w5[r5] not in cls_r
assert len(AD5) == 20 == 4 * 5
done("x.grp.homs.automorphisms.05 (concrete parts: steps 1 and 3, the classes, the witness, the count 20)")

# 06: rho on Q8: i -> j -> k -> i with signs kept; an automorphism of order 3, not inner
rho = {}
for x, y in ((ONE, ONE), (I, J), (J, K), (K, I)):
    rho[x], rho[neg(x)] = y, neg(y)
assert as_map(QQ, rho) in AQ8 and is_hom(QQ, QQ, rho)
assert any(rho[x] != x for x in QQ.el) and all(rho[rho[rho[x]]] == x for x in QQ.el)
assert as_map(QQ, rho) not in inner(QQ)
assert all(tomap(QQ, t)[I] in (I, neg(I)) for t in inner(QQ))
assert frozenset([I, neg(I)]) in QQ.classes() and rho[I] == J
assert not QQ.is_abelian()
# the other answer named under Marking: Q8 x C3 with rho on the first factor, identity on the second
QC = Group([(x, c) for x in QQ.el for c in range(3)],
           lambda u, v: (qmul(u[0], v[0]), (u[1] + v[1]) % 3), (ONE, 0), "Q8xC3")
rho3 = {(x, c): (rho[x], c) for (x, c) in QC.el}
assert not QC.is_abelian() and is_hom(QC, QC, rho3) and len(set(rho3.values())) == len(QC.el)
assert any(rho3[u] != u for u in QC.el) and all(rho3[rho3[rho3[u]]] == u for u in QC.el)
assert as_map(QC, rho3) not in inner(QC)
done("x.grp.homs.automorphisms.06")

# 07: Aut(Q) -- not checked by script (infinite group)

# 09: the finite groups of order at most 8 among our test groups with |G| > 2 have non-trivial Aut
for Gr, gens in ((cyclic(1), [0]), (cyclic(2), [1])):
    assert len(automorphisms(Gr, gens)) == 1
for Gr, gens in ((cyclic(3), [1]), (V, [(1, 0), (0, 1)]), (cyclic(4), [1]), (H, [(1, 0), (0, 1)]),
                 (dihedral(4), [r, s]), (QQ, [I, J])):
    assert len(automorphisms(Gr, gens)) > 1
E8 = Group([(a, b, c) for a in range(2) for b in range(2) for c in range(2)],
           lambda x, y: tuple((p + q) % 2 for p, q in zip(x, y)), (0, 0, 0), "C2^3")
swap = {x: (x[1], x[0], x[2]) for x in E8.el}
assert is_hom(E8, E8, swap) and any(swap[x] != x for x in E8.el)
done("x.grp.homs.automorphisms.09")

# 10: Inn(D4) and Inn(Q8) are both four-groups; D4 and Q8 differ in their number of involutions
for Gr in (D4, QQ):
    Inn = inner(Gr)
    assert len(Inn) == 4 and all(aut_group(Gr, Inn).order_of(x) <= 2 for x in Inn)
assert len([x for x in D4.el if D4.order_of(x) == 2]) == 5
assert len([x for x in QQ.el if QQ.order_of(x) == 2]) == 1
# the other answer named in the solution: S3 and S3 x C2, both with Inn of order 6 isomorphic to S3
S3C2 = Group([(x, c) for x in G.el for c in range(2)],
             lambda u, v: (compose(u[0], v[0]), (u[1] + v[1]) % 2), ((1, 2, 3), 0), "S3xC2")
assert len(S3C2.centre()) == 2 and len(inner(S3C2)) == 6 and len(inner(G)) == 6
assert not aut_group(S3C2, inner(S3C2)).is_abelian()
done("x.grp.homs.automorphisms.10 (part (a); (b) is a proof)")

# 11: Aut(Q8)
o4 = [x for x in QQ.el if QQ.order_of(x) == 4]
assert len(o4) == 6
cands = [(x, y) for x in o4 for y in o4 if y != x and y != neg(x)]
assert len(cands) == 24
for (x, y) in cands:
    assert qmul(x, x) == m1 and qmul(y, x) == neg(qmul(x, y))
    f = extend(QQ, [I, J], [x, y], QQ)
    assert f is not None and as_map(QQ, f) in AQ8
assert len(AQ8) == 24
subs = [frozenset([ONE, m1, I, mI]), frozenset([ONE, m1, J, mJ]), frozenset([ONE, m1, K, mK])]
kernel = [t for t in AQ8 if all(frozenset(tomap(QQ, t)[x] for x in S) == S for S in subs)]
assert set(kernel) == inner(QQ)
# the action on the three subgroups of order 4 realises all 3! = 6 permutations, so Out(Q8) ~ S3
acts = {tuple(subs.index(frozenset(tomap(QQ, t)[x] for x in S)) for S in subs) for t in AQ8}
assert len(acts) == 6 and len(AQ8) // len(inner(QQ)) == 6
done("x.grp.homs.automorphisms.11")

# 12: |Aut(D_n)| = n phi(n) for 3 <= n <= 8; Out order phi(n)/2 (n odd), phi(n) (n even)
for n in range(3, 9):
    Dn = dihedral(n)
    A = automorphisms(Dn, [(1, 0), (0, 1)])
    assert len(A) == n * phi(n)
    z = len(Dn.centre())
    assert z == (1 if n % 2 else 2)
    out = len(A) // len(inner(Dn))
    assert out == (phi(n) // 2 if n % 2 else phi(n))
    maps = set()
    for k in range(n):
        for j in range(n):
            fm = {(a, e): ((k * a + j * e) % n, e) for (a, e) in Dn.el}
            ok = gcd(k, n) == 1
            assert (as_map(Dn, fm) in A) == ok
            if ok:
                maps.add(as_map(Dn, fm))
    assert len(maps) == n * phi(n) and maps == A                 # the f_{k,j} are all different
assert [n * phi(n) for n in range(3, 9)] == [6, 8, 20, 12, 42, 32]
assert len(automorphisms(dihedral(2), [(1, 0), (0, 1)])) == 6
done("x.grp.homs.automorphisms.12 (the table and n = 2; the formulas on n = 3..8 only)")

# 13: identity of D4 inverts exactly 6 of 8 elements; c_i inverts 6 of 8 in Q8
assert len([x for x in D4.el if D4.inv[x] == x]) == 6
assert len([x for x in QQ.el if cI[x] == QQ.inv[x]]) == 6
# exhaustive for the test groups: an automorphism inverting more than 3/4 forces abelian
for Gr, A in ((G, AS3), (D4, AD4), (QQ, AQ8), (D5, AD5)):
    for t in A:
        f = tomap(Gr, t)
        n_inv = len([x for x in Gr.el if f[x] == Gr.inv[x]])
        assert 4 * n_inv <= 3 * len(Gr.el)
done("x.grp.homs.automorphisms.13 (the sharpness witness; the theorem on instances only)")

# 14
assert len(automorphisms(cyclic(4), [1])) == 2
assert len(AV) == 6
assert len(automorphisms(cyclic(6), [1])) == 2
assert len(automorphisms(C2xC3(), [(1, 0), (0, 1)])) == 2
assert len(automorphisms(cyclic(2), [1])) == 1 and len(automorphisms(cyclic(3), [1])) == 2
assert automorphisms(cyclic(3), [1]) == {(0, 1, 2), (0, 2, 1)}       # identity and inversion
done("x.grp.homs.automorphisms.14")

# 15
for n in range(1, 16):
    Cn = cyclic(n)
    sq = {x: (2 * x) % n for x in Cn.el}
    assert (len(set(sq.values())) == n) == (n % 2 == 1)
Hs = heisenberg3()
assert all(Hs.pw(x, 3) == Hs.e for x in Hs.el) and not Hs.is_abelian()
assert Hs.pw((1, 1, 1), 2) == (2, 2, 0)   # (a,b,c)^2 = (2a, 2b, 2c + ab)
assert all(V.inv[x] == x for x in V.el)
C2 = cyclic(2)
assert all(C2.inv[x] == x for x in C2.el)
done("x.grp.homs.automorphisms.15 (witnesses in (b) and (c); (a) on C_n, n < 16, only)")
