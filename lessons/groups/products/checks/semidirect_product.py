"""Checks of the concrete claims in 07-semidirect-product.md.

Run from the cluster directory: python3 checks/semidirect_product.py
Needs sympy only for the symbolic checks of Exercise 5 (pip install sympy).
Groups are finite sets of hashable elements with a multiplication. Cyclic groups are Z/n,
written additively. Permutations are tuples on 0..n-1 (points are numbered from 0 here, from 1
in the lesson) and compose right to left, as in the lesson: (s t)(i) = s(t(i)).
A semidirect product N x|_phi H has elements (n, h) and product (n1 phi_h1(n2), h1 h2).
"""
from fractions import Fraction
from itertools import product
from math import gcd

import sympy


def done(unit):
    print("ok", unit)


class Group:
    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.set = set(self.elements)
        self.mul = mul
        self.e = e
        assert len(self.set) == len(self.elements)

    def __len__(self):
        return len(self.elements)

    def inv(self, x):
        for y in self.elements:
            if self.mul(x, y) == self.e:
                return y
        raise AssertionError("no inverse")

    def power(self, x, k):
        out = self.e
        if k < 0:
            x, k = self.inv(x), -k
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y = self.mul(y, x)
            k += 1
        return k

    def is_group(self):
        el, m, e = self.elements, self.mul, self.e
        for x in el:
            if m(x, e) != x or m(e, x) != x:
                return False
            if not any(m(x, y) == e for y in el):
                return False
            for y in el:
                if m(x, y) not in self.set:
                    return False
        for x, y, z in product(el, repeat=3):
            if m(m(x, y), z) != m(x, m(y, z)):
                return False
        return True

    def centre(self):
        return {x for x in self.elements if all(self.mul(x, y) == self.mul(y, x) for y in self.elements)}

    def is_abelian(self):
        return len(self.centre()) == len(self)

    def order_counts(self):
        out = {}
        for x in self.elements:
            o = self.order(x)
            out[o] = out.get(o, 0) + 1
        return dict(sorted(out.items()))

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def classes(self):
        seen, out = set(), []
        for x in self.elements:
            if x not in seen:
                c = {self.conj(g, x) for g in self.elements}
                seen |= c
                out.append(c)
        return out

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

    def derived(self):
        comms = {self.mul(self.mul(x, y), self.mul(self.inv(x), self.inv(y)))
                 for x in self.elements for y in self.elements}
        return self.closure(list(comms))


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def compose(s, t):
    """s after t, right to left."""
    return tuple(s[t[i]] for i in range(len(t)))


def perm_group(gens):
    n = len(gens[0])
    e = tuple(range(n))
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for s in gens:
            y = compose(x, s)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return Group(sorted(seen), compose, e)


def cycles_to_perm(cycles, n):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def semidirect(N, H, phi):
    """phi(h) is a dict (or function) on N giving the automorphism phi_h."""
    table = {h: {n: (phi(h)[n] if isinstance(phi(h), dict) else phi(h)(n)) for n in N.elements} for h in H.elements}
    els = [(n, h) for n in N.elements for h in H.elements]

    def mul(x, y):
        (n1, h1), (n2, h2) = x, y
        return (N.mul(n1, table[h1][n2]), H.mul(h1, h2))

    G = Group(els, mul, (N.e, H.e))
    G.N, G.H, G.table = N, H, table
    return G


def mult_action(n, m, t):
    """C_n x| C_m with the generator of C_m acting as multiplication by t on Z/n."""
    assert gcd(t, n) == 1 and pow(t, m, n) == 1 % n
    return semidirect(cyclic(n), cyclic(m), lambda j: (lambda x: (pow(t, j, n) * x) % n))


def direct(N, H):
    return semidirect(N, H, lambda h: (lambda x: x))


def is_hom(A, B, f):
    return all(f[A.mul(x, y)] == B.mul(f[x], f[y]) for x in A.elements for y in A.elements)


def automorphisms(G, gens):
    """All automorphisms of G, found from the images of the generators."""
    gens = list(gens)
    out = []
    for imgs in product(G.elements, repeat=len(gens)):
        f = {G.e: G.e}
        todo = [G.e]
        ok = True
        while todo and ok:
            x = todo.pop()
            for s, t in zip(gens, imgs):
                y, fy = G.mul(x, s), G.mul(f[x], t)
                if y in f:
                    if f[y] != fy:
                        ok = False
                        break
                else:
                    f[y] = fy
                    todo.append(y)
        if ok and len(f) == len(G) and len(set(f.values())) == len(G) and is_hom(G, G, f):
            out.append(f)
    return out


def homs_count(H, Hgen, A_elements, A_mul, A_e):
    """Homomorphisms from the cyclic group H = <Hgen> into a group A: elements x with x^|H| = e."""
    m = len(H)
    count = 0
    for x in A_elements:
        y = A_e
        for _ in range(m):
            y = A_mul(y, x)
        if y == A_e:
            count += 1
    return count


def isomorphic_by_map(A, B, f):
    return len(set(f.values())) == len(A) == len(B) and is_hom(A, B, f)


# --- grp.products.pair-triangle-and-affine-maps ------------------------------------
r = cycles_to_perm([[0, 1, 2]], 3)   # (1 2 3)
s = cycles_to_perm([[1, 2]], 3)      # (2 3)
S3 = perm_group([r, s])
assert len(S3) == 6
e3 = tuple(range(3))
assert compose(compose(s, r), S3.inv(s)) == compose(r, r)          # s r s^-1 = r^-1 = r^2


def rs(i, j):
    return compose(S3.power(r, i), S3.power(s, j))


assert len({rs(i, j) for i in range(3) for j in range(2)}) == 6      # every symmetry is r^i s^j once
for i, j, k, l in product(range(3), range(2), range(3), range(2)):
    assert compose(rs(i, j), rs(k, l)) == rs((i + (-1) ** j * k) % 3, (j + l) % 2)
assert compose(r, s) == rs(1, 1) and compose(s, r) == rs(2, 1)
assert compose(rs(1, 1), rs(2, 1)) == rs(2, 0)


def affine(a, b, p=5):
    return tuple((a * x + b) % p for x in range(p))


for (b, a), (d, c) in product(product(range(5), range(1, 5)), repeat=2):
    assert compose(affine(a, b), affine(c, d)) == affine(a * c % 5, (b + a * d) % 5)
assert compose(affine(2, 1), affine(3, 4)) == affine(1, 4)            # (1,2)(4,3) = (4,1)
assert compose(affine(3, 4), affine(2, 1)) == affine(1, 2)            # (4,3)(1,2) = (2,1)
assert len({affine(a, b) for a in range(1, 5) for b in range(5)}) == 20
done("grp.products.pair-triangle-and-affine-maps")

# --- grp.products.semidirect-product-is-a-group, -inverse-and-powers, -structure (instances)
examples = [mult_action(3, 2, 2), mult_action(7, 3, 2), mult_action(5, 4, 2), mult_action(4, 4, 3),
            mult_action(8, 2, 3), mult_action(9, 3, 4), mult_action(5, 2, 4)]
examples = examples + [mult_action(7, 3, 1), mult_action(4, 2, 1), mult_action(2, 2, 1)]
for G in examples:
    N, H = G.N, G.H
    assert G.is_group() and len(G) == len(N) * len(H)
    for (n, h) in G.elements:
        # inverse (phi_{h^-1}(n^-1), h^-1)
        hi = H.inv(h)
        assert G.mul((n, h), (G.table[hi][N.inv(n)], hi)) == G.e
        # powers (n phi_h(n) ... phi_{h^{k-1}}(n), h^k)
        for k in range(1, 8):
            first = N.e
            for i in range(k):
                first = N.mul(first, G.table[H.power(h, i)][n])
            assert G.power((n, h), k) == (first, H.power(h, k))
    Nhat = {(n, H.e) for n in N.elements}
    Hhat = {(N.e, h) for h in H.elements}
    assert all(G.conj(g, x) in Nhat for g in G.elements for x in Nhat)
    assert Nhat & Hhat == {G.e}
    for h in H.elements:
        for n in N.elements:
            assert G.conj((N.e, h), (n, H.e)) == (G.table[h][n], H.e)
    # every element is (n,e)(e,h) once and (e,h)(m,e) once
    assert len({G.mul((n, H.e), (N.e, h)) for n in N.elements for h in H.elements}) == len(G)
    assert len({G.mul((N.e, h), (n, H.e)) for n in N.elements for h in H.elements}) == len(G)
done("grp.products.semidirect-product-is-a-group (instances)")
done("grp.products.semidirect-inverse-and-powers (instances)")
done("grp.products.semidirect-structure (instances)")

# realise as permutations: (n,h) -> (left translation by n after phi_h, h) is injective and multiplicative
for G in examples:
    N, H = G.N, G.H

    def rho(x):
        n, h = x
        return (tuple(N.mul(n, G.table[h][m]) for m in N.elements), h)

    imgs = {x: rho(x) for x in G.elements}
    assert len(set(imgs.values())) == len(G)
    for x, y in product(G.elements, repeat=2):
        a, b = imgs[x], imgs[y]
        assert imgs[G.mul(x, y)] == (compose(a[0], b[0]), H.mul(a[1], b[1]))
done("grp.products.semidirect-product-is-a-group.proof-realise-as-permutations (instances)")

# --- direct iff the action is trivial; abelian iff; centre (instances, including trivial ones)
cases = examples
for G in cases:
    N, H = G.N, G.H
    trivial = all(G.table[h][n] == n for h in H.elements for n in N.elements)
    Hhat = {(N.e, h) for h in H.elements}
    normal = all(G.conj(g, x) in Hhat for g in G.elements for x in Hhat)
    ident_hom = all(G.mul(x, y) == ((x[0] + y[0]) % len(N), (x[1] + y[1]) % len(H))
                    for x in G.elements for y in G.elements)
    assert trivial == normal == ident_hom
    assert G.is_abelian() == trivial          # N, H cyclic here
    Z = {(n, h) for (n, h) in G.elements
         if h in H.centre() and all(G.table[k][n] == n for k in H.elements)
         and all(G.table[h][m] == m for m in N.elements)}   # N abelian: conjugation by n^-1 is the identity
    assert Z == G.centre()
done("grp.products.semidirect-direct-iff-trivial-action (instances)")
done("grp.products.semidirect-abelian-iff (instances)")
done("grp.products.semidirect-centre (instances)")

# centre test with N non-abelian: S_3 x| C_2, C_2 acting by conjugation by (1 2)
t12 = cycles_to_perm([[0, 1]], 3)
C2 = cyclic(2)
G = semidirect(S3, C2, lambda h: (lambda x: S3.conj(t12, x) if h else x))
Zpred = {(n, h) for (n, h) in G.elements
         if all(G.table[k][n] == n for k in C2.elements)
         and all(G.table[h][m] == S3.conj(S3.inv(n), m) for m in S3.elements)}
assert Zpred == G.centre() and len(G.centre()) == 2
done("grp.products.semidirect-centre (non-abelian N instance)")

# --- commutation rule: b^j a^k b^-j = a^(k t^j) and the product formula, in C_n x| C_m
for (n, m, t) in [(7, 3, 2), (5, 4, 2), (9, 3, 4), (8, 2, 3), (8, 2, 5), (4, 4, 3), (13, 3, 3), (12, 2, 5)]:
    G = mult_action(n, m, t)
    a, b = (1, 0), (0, 1)
    assert G.conj(b, a) == G.power(a, t)
    for j in range(0, 2 * m + 1):
        for k in range(-n, n + 1):
            assert G.conj(G.power(b, j), G.power(a, k)) == G.power(a, k * t ** j)
    for i, j, k, l in product(range(n), range(m), range(n), range(m)):
        lhs = G.mul(G.mul(G.power(a, i), G.power(b, j)), G.mul(G.power(a, k), G.power(b, l)))
        assert lhs == G.mul(G.power(a, i + k * t ** j), G.power(b, j + l))
done("grp.products.commutation-rule-powers (instances)")
done("grp.products.commutation-rule-product (instances)")

# --- grp.products.eg-dihedral -------------------------------------------------------
# C_3 x| C_2 (inversion) is S_3 via (i, j) -> r^i s^j
G = mult_action(3, 2, 2)
f = {(i, j): rs(i, j) for (i, j) in G.elements}
assert isomorphic_by_map(G, S3, f)
# C_n x| C_2 (inversion) is the symmetry group of the n-gon, via (i, j) -> rho^i sigma^j
for n in range(3, 11):
    rho = tuple((x + 1) % n for x in range(n))
    sigma = tuple((-x) % n for x in range(n))
    Dn = perm_group([rho, sigma])
    assert len(Dn) == 2 * n
    G = mult_action(n, 2, n - 1)
    f = {(i, j): compose(Dn.power(rho, i), Dn.power(sigma, j)) for (i, j) in G.elements}
    assert isomorphic_by_map(G, Dn, f)
# infinite dihedral: (k, j)(l, m) = (k + (-1)^j l, j + m) is the composition of x -> (-1)^j x + k on Z (samples)
for k, j, l, m, x in product(range(-3, 4), range(2), range(-3, 4), range(2), range(-3, 4)):
    first = (-1) ** j * ((-1) ** m * x + l) + k
    assert first == (-1) ** ((j + m) % 2) * x + (k + (-1) ** j * l)
done("grp.products.eg-dihedral")

# --- grp.products.eg-order-21 -------------------------------------------------------
G = mult_action(7, 3, 2)
assert G.mul((1, 1), (1, 0)) == (3, 1)
assert G.mul((1, 0), (1, 1)) == (2, 1)
assert G.mul((4, 2), (3, 2)) == (2, 1)
assert G.power((1, 1), 3) == (0, 0) and G.order((1, 0)) == 7
assert not G.is_abelian()
assert pow(2, 3, 7) == 1
done("grp.products.eg-order-21")

# --- grp.products.eg-order-20-affine -------------------------------------------------
G = mult_action(5, 4, 2)
units = [pow(2, j, 5) for j in range(4)]
assert sorted(units) == [1, 2, 3, 4]
f = {(b, j): affine(pow(2, j, 5), b) for (b, j) in G.elements}
A = perm_group([affine(1, 1), affine(2, 0)])
assert len(A) == 20 and isomorphic_by_map(G, A, f)
done("grp.products.eg-order-20-affine")

# --- grp.products.eg-a4 -------------------------------------------------------------
V = [tuple(range(4)), cycles_to_perm([[0, 1], [2, 3]], 4), cycles_to_perm([[0, 2], [1, 3]], 4),
     cycles_to_perm([[0, 3], [1, 2]], 4)]
c = cycles_to_perm([[0, 1, 2]], 4)
A4 = perm_group([c, cycles_to_perm([[0, 1], [2, 3]], 4)])
assert len(A4) == 12
V4 = Group(V, compose, V[0])
C3 = Group([0, 1, 2], lambda x, y: (x + y) % 3, 0)
cinv = A4.inv(c)
# conjugation by c permutes the three involutions cyclically: (12)(34) -> (14)(23) -> (13)(24) -> (12)(34)
assert A4.conj(c, V[1]) == V[3] and A4.conj(c, V[3]) == V[2] and A4.conj(c, V[2]) == V[1]
# c has order 3, so gamma^j -> c^j is well defined; conjugation by c^j maps V onto V for every j
assert A4.order(c) == 3
for j in range(3):
    assert {A4.conj(A4.power(c, j), v) for v in V} == set(V)
    if j:
        assert all(A4.conj(A4.power(c, j), v) == A4.conj(c, A4.conj(A4.power(c, j - 1), v)) for v in V)
assert all(A4.power(c, j) not in V for j in (1, 2))
G = semidirect(V4, C3, lambda j: (lambda v: A4.conj(A4.power(c, j), v)))
f = {(v, j): compose(v, A4.power(c, j)) for (v, j) in G.elements}
assert isomorphic_by_map(G, A4, f)
done("grp.products.eg-a4")

# --- grp.products.eg-only-the-trivial-action ------------------------------------------
# |Aut(C_5)| = 4, |Aut(C_3)| = 2, |Aut(C_2)| = 1, |Aut(C_7)| = 6: coprime cases give only the trivial hom
for (n, m) in [(5, 3), (3, 5), (2, 3), (7, 5), (2, 7)]:
    U = [u for u in range(1, n) if gcd(u, n) == 1] if n > 1 else [0]
    count = sum(1 for u in U if pow(u, m, n) == 1 % n)
    assert gcd(len(U), m) == 1 and count == 1
done("grp.products.eg-only-the-trivial-action")

# --- grp.products.eg-c4-by-c4 -------------------------------------------------------
G = mult_action(4, 4, 3)
assert len(G) == 16 and G.order_counts() == {1: 1, 2: 3, 4: 12}
assert sorted(x for x in G.elements if G.order(x) == 2) == [(0, 2), (2, 0), (2, 2)]
assert G.mul((0, 1), (1, 0)) == (3, 1) and G.mul((1, 0), (0, 1)) == (1, 1)
for (x, j) in G.elements:
    assert G.mul((x, j), (x, j)) == (((x + (-1) ** j * x) % 4), (2 * j) % 4)
assert not G.is_abelian()
done("grp.products.eg-c4-by-c4")

# --- false statements ---------------------------------------------------------------
G = mult_action(3, 2, 2)
assert not G.is_abelian() and len(G) == 6
assert G.mul((1, 0), (0, 1)) == (1, 1) and G.mul((0, 1), (1, 0)) == (2, 1)
done("grp.products.false-semidirect-of-abelian-is-abelian")
assert G.mul((1, 1), (1, 1)) == (0, 0) and G.order((1, 1)) == 2
done("grp.products.false-semidirect-powers-coordinatewise")
# every C_2 x| C_3 is C_6: Aut(C_2) is trivial
assert len(automorphisms(cyclic(2), [1])) == 1
G = direct(cyclic(2), cyclic(3))
assert G.order((1, 1)) == 6
done("grp.products.false-semidirect-symmetric")
G = mult_action(3, 2, 2)
assert G.centre() == {(0, 0)}
assert len(cyclic(3).centre()) * len(cyclic(2).centre()) == 6
# (n, e) with n central in N need not be central: (1, 0) here
assert (1, 0) not in G.centre()
# for h != e, n need not be central in N: S_3 x| C_2 with c acting as conjugation by (1 2)
G = semidirect(S3, cyclic(2), lambda h: (lambda x: S3.conj(t12, x) if h else x))
assert S3.centre() == {e3} and (t12, 1) in G.centre()
assert S3.conj(t12, t12) == t12 and S3.inv(t12) == t12
# for (n, e), n central in N is necessary (instances, including non-abelian N)
for G in [G, mult_action(7, 3, 2), mult_action(4, 4, 3), mult_action(8, 2, 5)]:
    assert all(n in G.N.centre() for (n, h) in G.centre() if h == G.H.e)
done("grp.products.false-semidirect-centre-is-product")

# --- Connections: an inner action that does not factor through H -> N ---------------
QM = {('1', '1'): (1, '1'), ('1', 'i'): (1, 'i'), ('1', 'j'): (1, 'j'), ('1', 'k'): (1, 'k'),
      ('i', '1'): (1, 'i'), ('i', 'i'): (-1, '1'), ('i', 'j'): (1, 'k'), ('i', 'k'): (-1, 'j'),
      ('j', '1'): (1, 'j'), ('j', 'i'): (-1, 'k'), ('j', 'j'): (-1, '1'), ('j', 'k'): (1, 'i'),
      ('k', '1'): (1, 'k'), ('k', 'i'): (1, 'j'), ('k', 'j'): (-1, 'i'), ('k', 'k'): (-1, '1')}


def qmul(a, b):
    sgn, letter = QM[(a[1], b[1])]
    return (a[0] * b[0] * sgn, letter)


Q8 = Group([(sg, l) for sg in (1, -1) for l in '1ijk'], qmul, (1, '1'))
qi = (1, 'i')
G = semidirect(Q8, cyclic(2), lambda h: (lambda x: Q8.conj(qi, x) if h else x))
assert G.is_group() and any(Q8.conj(qi, x) != x for x in Q8.elements)
# the elements inducing conjugation by i are +i and -i, both of order 4
inducers = [g for g in Q8.elements if all(Q8.conj(g, x) == Q8.conj(qi, x) for x in Q8.elements)]
assert sorted(inducers) == [(-1, 'i'), (1, 'i')] and all(Q8.order(g) == 4 for g in inducers)
assert G.order_counts() == {1: 1, 2: 7, 4: 8}
assert direct(Q8, cyclic(2)).order_counts() == {1: 1, 2: 3, 4: 12}
done("Connections: Q_8 x| C_2 by conjugation by i is not Q_8 x C_2")
# a map C_3 -> Aut(C_3) that is not a homomorphism: 0 -> id, 1 -> inversion, 2 -> id
C3 = cyclic(3)
bad = {0: (lambda x: x), 1: (lambda x: (-x) % 3), 2: (lambda x: x)}
B = semidirect(C3, C3, lambda h: bad[h])
x, y, z = (0, 1), (0, 2), (1, 0)
assert B.mul(x, y) == (0, 0) and B.mul(B.mul(x, y), z) == (1, 0)
assert B.mul(y, z) == (1, 2) and B.mul(x, B.mul(y, z)) == (2, 0)
done("grp.products.false-semidirect-needs-only-a-map")
# phi_1 = the bijection of Z/3 swapping 0 and 1: a homomorphism C_2 -> Sym(Z/3), but no identity
sw = {0: 1, 1: 0, 2: 2}
assert all(sw[sw[x]] == x for x in range(3)) and sw[(1 + 1) % 3] != (sw[1] + sw[1]) % 3
B = semidirect(cyclic(3), cyclic(2), lambda h: (sw if h else {0: 0, 1: 1, 2: 2}))
assert B.mul((0, 1), (0, 0)) == (1, 1)
assert not any(all(B.mul(x, y) == y and B.mul(y, x) == y for y in B.elements) for x in B.elements)
done("grp.products.false-semidirect-twist-by-bijections")

# --- Exercise 1 ---------------------------------------------------------------------
G = mult_action(7, 3, 2)
assert G.mul((3, 1), (5, 2)) == (6, 0)
assert G.mul((5, 2), (3, 1)) == (3, 0)
assert G.inv((3, 1)) == (2, 2)
assert G.order((3, 1)) == 3 and G.order((3, 0)) == 7
assert all(G.order((a, j)) == 3 for a in range(7) for j in (1, 2))
D = mult_action(4, 2, 3)
assert D.mul((1, 1), (1, 0)) == (0, 1) and D.mul((1, 0), (1, 1)) == (2, 1)
assert D.order((1, 1)) == 2 and D.inv((1, 0)) == (3, 0) and D.inv((1, 1)) == (1, 1)
done("x.grp.products.semidirect-product.01")

# --- Exercise 2 ---------------------------------------------------------------------
# a b a^-1 = b^2, b^7 = e, a^3 = e, realised in C_7 x| C_3 with b = (1,0), a = (0,1)
G = mult_action(7, 3, 2)
b, a = (1, 0), (0, 1)
assert G.conj(a, b) == G.power(b, 2)
for i, v, u, j in product(range(7), range(3), range(7), range(3)):
    lhs = G.mul(G.mul(G.power(b, i), G.power(a, v)), G.mul(G.power(b, u), G.power(a, j)))
    assert lhs == G.mul(G.power(b, i + u * 2 ** v), G.power(a, v + j))
x = G.mul(G.power(b, 3), G.power(a, 2))
y = G.mul(G.power(b, 5), G.power(a, 2))
assert G.mul(x, y) == G.mul(G.power(b, 2), a)
assert G.inv(x) == G.mul(b, a)
# the wrong transfer b^(i + v k^u) a^(v + j) fails here
assert G.mul(x, y) != G.mul(G.power(b, 3 + 2 * 2 ** 5), G.power(a, 4))
done("x.grp.products.semidirect-product.02")

# --- Exercise 3 ---------------------------------------------------------------------
G = mult_action(3, 2, 2)
assert not G.is_abelian()
assert G.conj((1, 0), (0, 1)) == (2, 1)
done("x.grp.products.semidirect-product.03")

# --- Exercise 4 ---------------------------------------------------------------------
G = mult_action(3, 2, 2)
assert G.power((1, 1), 2) == (0, 0)
assert max(G.order(x) for x in G.elements) == 3
done("x.grp.products.semidirect-product.04")

# --- Exercise 5: (a, b)(c, d) = (ac, ad + b) ------------------------------------------
a_, b_, c_, d_, p_, q_ = sympy.symbols("a b c d p q")


def amul(x, y):
    return (sympy.expand(x[0] * y[0]), sympy.expand(x[0] * y[1] + x[1]))


X, Y, Z = (a_, b_), (c_, d_), (p_, q_)
assert amul(amul(X, Y), Z) == amul(X, amul(Y, Z))
assert amul((1, 0), X) == X and amul(X, (1, 0)) == X
assert amul((0, b_), Y)[0] == 0
inv = (1 / a_, -b_ / a_)
assert tuple(sympy.simplify(t) for t in amul(X, inv)) == (1, 0)
assert tuple(sympy.simplify(t) for t in amul(inv, X)) == (1, 0)
# the map R x| R^* -> this group, (b, a) -> (a, b), with (b, a)(d, c) = (b + a d, a c)
sd = (b_ + a_ * d_, a_ * c_)
assert amul((a_, b_), (c_, d_)) == (sympy.expand(sd[1]), sympy.expand(sd[0]))
assert amul((2, 0), (1, 1)) == (2, 2) and amul((1, 1), (2, 0)) == (2, 1)
# conjugating (a, 0) by (1, 1) gives (a, 1 - a)
conj = amul(amul((1, 1), (a_, 0)), (1, -1))
assert conj == (a_, sympy.expand(1 - a_))
# translations normal: (a, b)(1, x)(a, b)^-1 = (1, a x)
conjT = amul(amul((a_, b_), (1, d_)), inv)
assert tuple(sympy.simplify(t) for t in conjT) == (1, sympy.expand(a_ * d_))
# the centre is trivial (instance with exact rationals)
F = Fraction
samples = [(F(u), F(v)) for u in (-2, -1, F(1, 2), 1, 3) for v in (-1, 0, F(1, 3), 2)]


def fmul(x, y):
    return (x[0] * y[0], x[0] * y[1] + x[1])


assert [x for x in samples if all(fmul(x, y) == fmul(y, x) for y in samples)] == [(F(1), F(0))]
done("x.grp.products.semidirect-product.05")

# --- Exercise 6 ---------------------------------------------------------------------
U8 = [1, 3, 5, 7]
assert sum(1 for u in U8 if u * u % 8 == 1) == 4
assert sorted(u for u in range(1, 7) if pow(u, 3, 7) == 1) == [1, 2, 4]
assert sorted(u for u in range(1, 5) if pow(u, 4, 5) == 1) == [1, 2, 3, 4]
assert len(automorphisms(cyclic(8), [1])) == 4
Vk = direct(cyclic(2), cyclic(2))
autV = automorphisms(Vk, [(1, 0), (0, 1)])
assert len(autV) == 6


def fcomp(f, g, G):
    return tuple(f[g[x]] for x in G.elements)


def count_solutions(auts, G, m):
    ids = tuple(G.elements)
    keys = [tuple(f[x] for x in G.elements) for f in auts]
    idx = {x: i for i, x in enumerate(G.elements)}
    count = 0
    for k in keys:
        y = ids
        for _ in range(m):
            y = tuple(k[idx[z]] for z in y)
        if y == ids:
            count += 1
    return count


assert count_solutions(autV, Vk, 3) == 3
C33 = direct(cyclic(3), cyclic(3))
aut33 = automorphisms(C33, [(1, 0), (0, 1)])
assert len(aut33) == 48
assert count_solutions(aut33, C33, 2) == 14
assert count_solutions(automorphisms(cyclic(3), [1]), cyclic(3), 5) == 1
assert count_solutions(automorphisms(cyclic(5), [1]), cyclic(5), 3) == 1
done("x.grp.products.semidirect-product.06")

# --- Exercise 7 ---------------------------------------------------------------------
assert mult_action(5, 4, 2).order_counts() == {1: 1, 2: 5, 4: 10, 5: 4}
G = mult_action(9, 3, 4)
assert G.order_counts() == {1: 1, 3: 8, 9: 18}
assert (1 + 4 + 16) % 9 == 3 and (1 + 7 + 49) % 9 == 3
assert all(G.power((a, j), 3) == ((3 * a) % 9, 0) for a in range(9) for j in (1, 2))
assert not G.is_abelian()
done("x.grp.products.semidirect-product.07")

# --- Exercise 8 (instances of the all-n answer) ----------------------------------------
for n in range(1, 31):
    G = semidirect(cyclic(n), cyclic(2), lambda j, n=n: (lambda x: (-x) % n if j else x))
    Z = G.centre()
    if n <= 2:
        assert len(Z) == 2 * n
    elif n % 2:
        assert Z == {(0, 0)}
    else:
        assert Z == {(0, 0), (n // 2, 0)}
assert mult_action(7, 3, 2).centre() == {(0, 0)}
assert mult_action(4, 4, 3).centre() == {(0, 0), (2, 0), (0, 2), (2, 2)}
done("x.grp.products.semidirect-product.08 (instances)")

# --- Exercise 9: line (e) is false in C_7 x|_2 C_3 (additively: phi_k(phi_{k^-1}(-m)) = -m) -------
Sx = mult_action(7, 3, 2)
T = Sx.table
m_, k_ = 1, 1
lhs = T[k_][T[(-k_) % 3][(-m_) % 7]]
rhs = (T[k_][(-m_) % 7] + T[(-k_) % 3][(-m_) % 7]) % 7
assert lhs == (-m_) % 7 and lhs != rhs
# the conclusion (m phi_k(n) m^-1, e): in this abelian N it is (phi_k(n), 0)
for (m1, k1) in Sx.elements:
    for n1 in range(7):
        assert Sx.conj((m1, k1), (n1, 0)) == (T[k1][n1], 0)
done("x.grp.products.semidirect-product.09 (line (e) instance)")

# --- Exercise 10 --------------------------------------------------------------------
G = semidirect(S3, C2, lambda h: (lambda x: S3.conj(t12, x) if h else x))
assert any(S3.conj(t12, x) != x for x in S3.elements)          # the action is not trivial
Dp = direct(S3, C2)
ident = {x: x for x in G.elements}
assert not is_hom(G, Dp, ident)
psi = {0: e3, 1: t12}
theta = {(n, h): (compose(n, psi[h]), h) for (n, h) in G.elements}
assert isomorphic_by_map(G, Dp, theta)
# the agreeing pairs are those with phi_{h1}(n2) = n2
comp = {(e3, 0), (t12, 1)}
assert all(G.mul(c_, (n, 0)) == G.mul((n, 0), c_) for c_ in comp for n in S3.elements)
assert {x for x in G.elements if theta[x][0] == e3} == comp
assert theta[(t12, 1)] == (e3, 1)
agree = {(x, y) for x in G.elements for y in G.elements if G.mul(x, y) == Dp.mul(x, y)}
assert agree == {(x, y) for x in G.elements for y in G.elements if G.table[x[1]][y[0]] == y[0]}
done("x.grp.products.semidirect-product.10")

# --- Exercise 11 --------------------------------------------------------------------
for (p, q, t) in [(11, 5, 3), (13, 3, 3), (19, 3, 7)]:
    assert pow(t, q, p) == 1 and t % p != 1
    G = mult_action(p, q, t)
    assert len(G) == p * q and not G.is_abelian()
# the admissible t listed in the Answer: exactly the elements of order q modulo p
for (p, q, ts) in [(11, 5, {3, 4, 5, 9}), (13, 3, {3, 9}), (19, 3, {7, 11})]:
    assert {u for u in range(2, p) if pow(u, q, p) == 1} == ts
    for t in ts:
        assert not mult_action(p, q, t).is_abelian()
assert (5 - 1) % 3 != 0 and (3 - 1) % 5 != 0
assert sum(1 for u in range(1, 5) if pow(u, 3, 5) == 1) == 1
assert sum(1 for u in range(1, 3) if pow(u, 5, 3) == 1) == 1
assert direct(cyclic(5), cyclic(3)).order((1, 1)) == 15
assert direct(cyclic(3), cyclic(5)).order((1, 1)) == 15
done("x.grp.products.semidirect-product.11")

# --- Exercise 12 --------------------------------------------------------------------
G = mult_action(7, 3, 2)
gens = [(1, 0), (0, 1)]


def homs_from_G(G, gens, B):
    out = []
    for imgs in product(B.elements, repeat=len(gens)):
        f = {G.e: B.e}
        todo, ok = [G.e], True
        while todo and ok:
            x = todo.pop()
            for s_, t_ in zip(gens, imgs):
                y, fy = G.mul(x, s_), B.mul(f[x], t_)
                if y in f:
                    if f[y] != fy:
                        ok = False
                        break
                else:
                    f[y] = fy
                    todo.append(y)
        if ok and is_hom(G, B, f):
            out.append(f)
    return out


assert all(len(set(f.values())) == 1 for f in homs_from_G(G, gens, cyclic(7)))
proj = {(n, h): h for (n, h) in G.elements}
assert is_hom(G, cyclic(3), proj) and len(set(proj.values())) == 3
assert len(homs_from_G(G, gens, cyclic(3))) == 3
assert G.derived() == {(x, 0) for x in range(7)}
done("x.grp.products.semidirect-product.12")

# --- Exercise 13 --------------------------------------------------------------------
G = mult_action(7, 3, 2)
cl = sorted(len(c) for c in G.classes())
assert cl == [1, 3, 3, 7, 7]
assert {frozenset(c) for c in G.classes() if len(c) == 3} == {frozenset({(1, 0), (2, 0), (4, 0)}),
                                                               frozenset({(3, 0), (5, 0), (6, 0)})}
assert {frozenset(c) for c in G.classes() if len(c) == 7} == {frozenset((a, 1) for a in range(7)),
                                                               frozenset((a, 2) for a in range(7))}
G = mult_action(5, 4, 2)
assert sorted(len(c) for c in G.classes()) == [1, 4, 5, 5, 5]
for j in range(1, 4):
    assert frozenset((a, j) for a in range(5)) in {frozenset(c) for c in G.classes()}
done("x.grp.products.semidirect-product.13")

# --- Exercise 14 (instances) ---------------------------------------------------------
for G in [mult_action(7, 3, 2), mult_action(5, 4, 2), mult_action(9, 3, 4), mult_action(8, 2, 3)]:
    Nhat = {(n, 0) for n in G.N.elements}
    C = {x for x in G.elements if all(G.mul(x, y) == G.mul(y, x) for y in Nhat)}
    assert C == Nhat
# hypotheses dropped: S_3 itself (N non-abelian), C_3 x C_2 (action not injective)
assert len(S3.centre()) == 1
G = direct(cyclic(3), cyclic(2))
assert len({x for x in G.elements if all(G.mul(x, (n, 0)) == G.mul((n, 0), x) for n in range(3))}) == 6
done("x.grp.products.semidirect-product.14 (instances)")

# --- Exercise 15 (instances) ---------------------------------------------------------
for n in range(3, 13):
    G = mult_action(n, 2, n - 1)
    two = {((2 * k) % n, 0) for k in range(n)}
    assert G.derived() == two and len(two) == n // gcd(n, 2)
G = mult_action(5, 4, 2)
assert G.derived() == {(k, 0) for k in range(5)}
G = semidirect(S3, C2, lambda h: (lambda x: S3.conj(t12, x) if h else x))
assert all(x[1] == 0 for x in G.derived())
done("x.grp.products.semidirect-product.15 (instances)")

# --- Exercise 16 (instances) ---------------------------------------------------------
for (p, q) in [(7, 3), (5, 2), (13, 3), (11, 5), (7, 2), (31, 5), (13, 2)]:
    t = next(u for u in range(2, p) if pow(u, q, p) == 1)
    G = mult_action(p, q, t)
    assert G.order_counts() == {1: 1, p: p - 1, q: p * (q - 1)}
done("x.grp.products.semidirect-product.16 (instances)")

# --- Exercise 17 (instances) ---------------------------------------------------------
for n in range(3, 10):
    rho = tuple((x + 1) % n for x in range(n))
    sigma = tuple((-x) % n for x in range(n))
    assert compose(compose(sigma, rho), sigma) == perm_group([rho]).inv(rho)
    G = mult_action(n, 2, n - 1)
    Sn_img = {(i, j): compose(perm_group([rho]).power(rho, i), sigma if j else tuple(range(n)))
              for (i, j) in G.elements}
    P = perm_group([rho, sigma])
    assert isomorphic_by_map(G, P, Sn_img)
for p in (3, 5, 7, 11):
    g = next(u for u in range(2, p) if all(pow(u, k, p) != 1 for k in range(1, p - 1))) if p > 3 else 2
    G = mult_action(p, p - 1, g)
    f = {(b_, j): affine(pow(g, j, p), b_, p) for (b_, j) in G.elements}
    P = perm_group([affine(1, 1, p), affine(g, 0, p)])
    assert len(P) == p * (p - 1) and isomorphic_by_map(G, P, f)
done("x.grp.products.semidirect-product.17 (instances)")

# --- Exercise 18 (instances) ---------------------------------------------------------
def roots(n):
    return [t for t in range(n) if (t * t) % n == 1 % n]


assert roots(8) == [1, 3, 5, 7] and roots(12) == [1, 5, 7, 11] and roots(15) == [1, 4, 11, 14]
inv_count = {t: sum(1 for x in mult_action(8, 2, t).elements if mult_action(8, 2, t).order(x) == 2)
             for t in (3, 5, 7)}
assert inv_count == {7: 9, 3: 5, 5: 3}
for t in (3, 5):
    G = mult_action(8, 2, t)
    assert not G.is_abelian()
    assert any(G.order((a, 1)) > 2 for a in range(8))


def dihedral_like(n, t):
    return mult_action(n, 2, t)


# explicit isomorphisms: C_12 x|_5 C_2 = (C_3 x|_-1 C_2) x C_4 ; C_12 x|_7 C_2 = C_3 x (C_4 x|_-1 C_2)
S = mult_action(3, 2, 2)
D4 = mult_action(4, 2, 3)
G = dihedral_like(12, 5)
P = direct(S, cyclic(4))
f = {(x, j): ((x % 3, j), x % 4) for (x, j) in G.elements}
assert isomorphic_by_map(G, P, f)
G = dihedral_like(12, 7)
P = direct(cyclic(3), D4)
f = {(x, j): (x % 3, (x % 4, j)) for (x, j) in G.elements}
assert isomorphic_by_map(G, P, f)
# C_15 x|_4 C_2 = C_3 x D_5 ; C_15 x|_11 C_2 = S_3 x C_5
D5 = mult_action(5, 2, 4)
G = dihedral_like(15, 4)
P = direct(cyclic(3), D5)
f = {(x, j): (x % 3, (x % 5, j)) for (x, j) in G.elements}
assert isomorphic_by_map(G, P, f)
G = dihedral_like(15, 11)
P = direct(S, cyclic(5))
f = {(x, j): ((x % 3, j), x % 5) for (x, j) in G.elements}
assert isomorphic_by_map(G, P, f)
centres = {(n, t): len(dihedral_like(n, t).centre()) for n in (12, 15) for t in roots(n)}
assert centres == {(12, 1): 24, (12, 5): 4, (12, 7): 6, (12, 11): 2,
                   (15, 1): 30, (15, 4): 3, (15, 11): 5, (15, 14): 1}
assert [n for n in range(3, 31) if [t for t in roots(n) if t not in (1, n - 1)]] == [8, 12, 15, 16, 20, 21, 24, 28, 30]
for n, t in [(12, 5), (12, 7), (15, 4), (15, 11)]:
    G = dihedral_like(n, t)
    assert not G.is_abelian() and any(G.order((a, 1)) > 2 for a in range(n))


# the criterion: a root of t^2 = 1 other than +-1 exists iff 8 | n, or 4 | n and an odd prime divides n,
# or two distinct odd primes divide n
def odd_primes(n):
    ps, m, p = set(), n, 3
    while m % 2 == 0:
        m //= 2
    while m > 1:
        if m % p == 0:
            ps.add(p)
            m //= p
        else:
            p += 2
    return ps


for n in range(3, 301):
    other = [t for t in roots(n) if t not in (1, n - 1)]
    crit = n % 8 == 0 or (n % 4 == 0 and odd_primes(n)) or len(odd_primes(n)) >= 2
    assert bool(other) == bool(crit), n
done("x.grp.products.semidirect-product.18 (instances)")

# --- Exercise 19 (instances) ---------------------------------------------------------
for (n, m, t) in [(7, 3, 2), (9, 3, 4), (8, 2, 3), (5, 4, 2), (13, 3, 3)]:
    G = mult_action(n, m, t)
    a, b = (1, 0), (0, 1)
    assert G.conj(G.power(b, m), a) == G.power(a, t ** m) == a
    assert (t ** m - 1) % n == 0
done("x.grp.products.semidirect-product.19 (instances)")

# --- Exercise 20 (samples in Z x| C_2) -------------------------------------------------
def zmul(x, y):
    return (x[0] + (-1) ** x[1] * y[0], (x[1] + y[1]) % 2)


assert zmul((0, 1), (0, 1)) == (0, 0) and zmul((1, 1), (1, 1)) == (0, 0)
assert zmul((1, 1), (0, 1)) == (1, 0)
for a in range(-5, 6):
    conj = zmul(zmul((1, 0), (a, 1)), (-1, 0))
    assert conj == (a + 2, 1)
    assert zmul(conj, (a, 1)) == (2, 0)
done("x.grp.products.semidirect-product.20 (samples)")
