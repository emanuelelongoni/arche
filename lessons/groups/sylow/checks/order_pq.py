"""Checks of the concrete claims in 06-order-pq.md.

Run from the cluster directory: python3 checks/order_pq.py
Needs sympy (pip install sympy).

Three kinds of object are used, none of which relies on sympy's convention for multiplying permutations:

* the order of a group given by generators and relations, found by coset enumeration over the
  trivial subgroup (sympy's Todd-Coxeter routine);
* the model M(m, n, t): the pairs (i, j) in Z/m x Z/n with (i, j)(i', j') = (i + t^j i', j + j'),
  defined when t^n = 1 mod m, in which a = (1, 0), b = (0, 1) and b a b^-1 = a^t;
* maps of Z/q to itself, stored as tuples f with f[x] the image of x; compose(f, g) is "f after g",
  the lesson's right-to-left product fg.
"""
from itertools import permutations, product
from math import gcd, lcm

from sympy import divisors, isprime, primerange
from sympy.combinatorics.coset_table import coset_enumeration_r
from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.named_groups import DihedralGroup


def done(unit):
    print("ok", unit)


# --- groups given by generators and relations ---------------------------------------
FREE, FA, FB = free_group("a, b")


def presented_order(m, n, t):
    """Order of <a, b | a^m = b^n = e, b a b^-1 = a^t>."""
    group = FpGroup(FREE, [FA**m, FB**n, FB * FA * FB**-1 * FA**(-t)])
    table = coset_enumeration_r(group, [])
    table.compress()
    return len(table.table)


# --- a finite group as a list of elements with a multiplication ------------------------
class Group:
    def __init__(self, elements, mul, e):
        self.elements, self.mul, self.e = list(elements), mul, e
        self.index = set(self.elements)

    def power(self, x, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order_of(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def inverse(self, x):
        return self.power(x, self.order_of(x) - 1)

    def conj(self, g, x):
        """g x g^-1"""
        return self.mul(self.mul(g, x), self.inverse(g))

    def generated(self, gens):
        seen, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(g, x)
                    if y not in seen:
                        seen.add(y)
                        new.append(y)
            frontier = new
        return frozenset(seen)

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elements for y in self.elements)

    def order_census(self):
        census = {}
        for x in self.elements:
            k = self.order_of(x)
            census[k] = census.get(k, 0) + 1
        return census

    def cyclic_subgroups_of_order(self, k):
        return {self.generated([x]) for x in self.elements if self.order_of(x) == k}

    def centre(self):
        return [z for z in self.elements if all(self.mul(z, x) == self.mul(x, z) for x in self.elements)]

    def classes(self):
        left, out = set(self.elements), []
        while left:
            x = next(iter(left))
            cls = {self.conj(g, x) for g in self.elements}
            out.append(cls)
            left -= cls
        return out

    def is_group(self):
        E = self.elements
        closed = all(self.mul(x, y) in self.index for x in E for y in E)
        assoc = all(self.mul(self.mul(x, y), z) == self.mul(x, self.mul(y, z)) for x in E for y in E for z in E)
        unit = all(self.mul(self.e, x) == x == self.mul(x, self.e) for x in E)
        inverses = all(any(self.mul(x, y) == self.e for y in E) for x in E)
        return closed and assoc and unit and inverses


def model(m, n, t):
    """M(m, n, t): pairs (i, j) with (i, j)(i', j') = (i + t^j i', j + j'). Needs t^n = 1 mod m."""
    assert pow(t, n, m) == 1 % m
    tp = [pow(t, j, m) for j in range(n)]

    def mul(x, y):
        return ((x[0] + tp[x[1]] * y[0]) % m, (x[1] + y[1]) % n)

    G = Group([(i, j) for i in range(m) for j in range(n)], mul, (0, 0))
    G.a, G.b, G.m, G.n, G.t = (1 % m, 0), (0, 1 % n), m, n, t % m
    return G


def relations_hold(G, a, b, m, n, t):
    """a^m = e, b^n = e and b a b^-1 = a^t in G."""
    return G.power(a, m) == G.e and G.power(b, n) == G.e and G.conj(b, a) == G.power(a, t % m)


def is_isomorphism(G, H, f):
    """f, a dict from the elements of G to elements of H, is a bijective homomorphism."""
    if set(f) != G.index or set(f.values()) != H.index or len(G.elements) != len(H.elements):
        return False
    return all(f[G.mul(x, y)] == H.mul(f[x], f[y]) for x in G.elements for y in G.elements)


def compose(f, g):
    """f after g"""
    return tuple(f[x] for x in g)


def affine(c, d, q):
    """x -> c x + d on Z/q"""
    return tuple((c * x + d) % q for x in range(q))


def affine_group(q, multipliers):
    maps = [affine(c, d, q) for c in multipliers for d in range(q)]
    return Group(maps, compose, affine(1, 0, q))


def roots_of_one(p, q):
    """The t in 1..q-1 with t^p = 1 mod q."""
    return [t for t in range(1, q) if pow(t, p, q) == 1]


def allowed_sylow_counts(order, p):
    """Divisors of the index of a Sylow p-subgroup that are 1 mod p."""
    index = order
    while index % p == 0:
        index //= p
    return [d for d in divisors(index) if d % p == 1]


PAIRS_WITH_TWO = [(2, 3), (2, 5), (2, 7), (3, 7), (2, 11), (3, 13), (5, 11)]   # p divides q - 1
PAIRS_WITH_ONE = [(3, 5), (3, 11), (5, 7), (5, 17), (7, 11)]                    # p does not divide q - 1

# --- grp.sylow.pair-order-15-and-order-21 ---------------------------------------------
assert allowed_sylow_counts(15, 3) == [1] and allowed_sylow_counts(15, 5) == [1]
assert roots_of_one(3, 5) == [1]                       # no c other than 1 with c^3 = 1 modulo 5
assert allowed_sylow_counts(21, 3) == [1, 7] and allowed_sylow_counts(21, 7) == [1]
assert roots_of_one(3, 7) == [1, 2, 4]
A21 = affine_group(7, [1, 2, 4])
assert len(set(A21.elements)) == 21 and A21.is_group()
alpha, beta = affine(1, 1, 7), affine(2, 0, 7)
assert compose(beta, alpha) == affine(2, 2, 7) and compose(alpha, beta) == affine(2, 1, 7)
assert not A21.is_abelian()
assert A21.order_census() == {1: 1, 7: 6, 3: 14}
assert all(A21.order_of(affine(1, d, 7)) == 7 for d in range(1, 7))
threes = A21.cyclic_subgroups_of_order(3)
assert len(threes) == 7 and len(A21.cyclic_subgroups_of_order(7)) == 1
# each map with c != 1 fixes exactly one point; the subgroups of order 3 are the seven point stabilisers
for f in A21.elements:
    if f[1] != (f[0] + 1) % 7:
        assert sum(1 for x in range(7) if f[x] == x) == 1
assert threes == {frozenset(f for f in A21.elements if f[x] == x) for x in range(7)}
done("grp.sylow.pair-order-15-and-order-21")

# --- grp.sylow.order-pq-structure: the arithmetic, and instances in the models -----------
for q in primerange(3, 60):
    for p in primerange(2, q):
        assert allowed_sylow_counts(p * q, q) == [1]
        counts = allowed_sylow_counts(p * q, p)
        assert counts == ([1, q] if (q - 1) % p == 0 else [1])
for p, q in PAIRS_WITH_TWO:
    for t in roots_of_one(p, q):
        G = model(q, p, t)
        assert G.is_group() and len(G.elements) == p * q
        assert len(G.cyclic_subgroups_of_order(q)) == 1
        n_p = len(G.cyclic_subgroups_of_order(p))
        cyclic = any(G.order_of(x) == p * q for x in G.elements)
        assert n_p == (1 if t == 1 else q) and cyclic == (t == 1) == G.is_abelian()
        if t != 1:                                  # every element outside Q has order p
            assert G.order_census() == {1: 1, q: q - 1, p: p * q - q}
done("grp.sylow.order-pq-structure (the arithmetic for p < q < 60; the conclusions in the models)")

# --- grp.sylow.roots-of-one-mod-q -----------------------------------------------------
for q in primerange(3, 80):
    for p in primerange(2, q):
        R = roots_of_one(p, q)
        assert len(R) == (p if (q - 1) % p == 0 else 1)
        for u in R:
            if u != 1:                              # every root other than 1 generates all the roots
                assert sorted(pow(u, k, q) for k in range(p)) == R
done("grp.sylow.roots-of-one-mod-q (all primes p < q < 80)")

# --- grp.sylow.affine-group-of-order-pq and grp.sylow.eg-affine-maps ----------------------
assert roots_of_one(5, 11) == [1, 3, 4, 5, 9] and roots_of_one(3, 13) == [1, 3, 9]
for p, q in PAIRS_WITH_TWO:
    R = roots_of_one(p, q)
    A = affine_group(q, R)
    assert len(set(A.elements)) == p * q and A.is_group() and not A.is_abelian()
    alpha = affine(1, 1, q)
    assert A.order_of(alpha) == q
    for u in R[1:]:
        beta = affine(u, 0, q)
        assert A.order_of(beta) == p
        assert A.conj(beta, alpha) == A.power(alpha, u)             # beta alpha beta^-1 = alpha^u
        assert A.generated([alpha, beta]) == A.index
        for i in range(q):
            for j in range(p):                                      # alpha^i beta^j is x -> u^j x + i
                assert compose(A.power(alpha, i), A.power(beta, j)) == affine(pow(u, j, q), i, q)
        # the model M(q, p, u) is this group: (i, j) -> alpha^i beta^j is an isomorphism
        G = model(q, p, u)
        assert is_isomorphism(G, A, {(i, j): affine(pow(u, j, q), i, q) for (i, j) in G.elements})
    assert len(A.cyclic_subgroups_of_order(q)) == 1 and len(A.cyclic_subgroups_of_order(p)) == q
    assert A.cyclic_subgroups_of_order(p) == {frozenset(f for f in A.elements if f[x] == x) for x in range(q)}
    assert A.order_census() == {1: 1, q: q - 1, p: q * (p - 1)}
# q = 7, p = 3 and q = 11, p = 5, as the example states them
assert affine_group(7, [1, 2, 4]).order_census() == {1: 1, 7: 6, 3: 14}
assert affine_group(11, [1, 3, 4, 5, 9]).order_census() == {1: 1, 11: 10, 5: 44}
assert compose(affine(2, 0, 7), compose(affine(1, 1, 7), affine(4, 0, 7))) == affine(1, 2, 7)   # beta alpha beta^-1 = alpha^2
done("grp.sylow.affine-group-of-order-pq (seven pairs p, q)")
done("grp.sylow.eg-affine-maps")

# --- grp.sylow.order-pq-relation and grp.sylow.nonabelian-order-pq-is-affine: instances -----
for p, q in PAIRS_WITH_TWO:
    for t in roots_of_one(p, q)[1:]:
        G = model(q, p, t)
        Q = [x for x in G.elements if G.order_of(x) == q]
        outside = [x for x in G.elements if G.order_of(x) == p]
        for a in Q[:2]:
            for b in outside:
                s = next(s for s in range(1, q) if G.conj(b, a) == G.power(a, s))
                assert pow(s, p, q) == 1 and s != 1
                # part 5: for k >= 1 with p not dividing k, b^k conjugates a to a^(s^k)
                for k in range(1, 2 * p + 1):
                    if k % p:
                        bk = G.power(b, k)
                        assert G.order_of(bk) == p and G.conj(bk, a) == G.power(a, pow(s, k, q))
                # the action on the cosets a^i P, in the coordinate i: a is x -> x + 1 and b is x -> s x
                P = G.generated([b])
                coset = {i: frozenset(G.mul(G.power(a, i), y) for y in P) for i in range(q)}
                label = {c: i for i, c in coset.items()}
                assert len(label) == q
                act = lambda g: tuple(label[frozenset(G.mul(g, y) for y in coset[i])] for i in range(q))
                assert act(a) == affine(1, 1, q) and act(b) == affine(s, 0, q)
                if a == Q[0] and b in outside[:3]:
                    images = {g: act(g) for g in G.elements}
                    assert is_isomorphism(G, affine_group(q, roots_of_one(p, q)), images)
done("grp.sylow.order-pq-relation and grp.sylow.nonabelian-order-pq-is-affine (instances in the models)")

# --- grp.sylow.order-pq-presentation ----------------------------------------------------
for p, q in PAIRS_WITH_TWO + PAIRS_WITH_ONE:
    R = roots_of_one(p, q)
    for t in R:
        assert presented_order(q, p, t) == p * q                    # the order, by coset enumeration
        G = model(q, p, t)
        assert relations_hold(G, G.a, G.b, q, p, t)                 # the model satisfies the relations
        assert G.generated([G.a, G.b]) == G.index
        assert G.is_abelian() == (t == 1)
        # the action on normal forms: A(i, j) = (i + 1, j), B(i, j) = (t i, j + 1)
        X = [(i, j) for i in range(q) for j in range(p)]
        pos = {x: k for k, x in enumerate(X)}
        A = tuple(pos[((i + 1) % q, j)] for (i, j) in X)
        B = tuple(pos[((t * i) % q, (j + 1) % p)] for (i, j) in X)
        S = Group([], compose, tuple(range(p * q)))
        assert relations_hold(S, A, B, q, p, t)
        for i in range(q):
            for j in range(p):
                assert compose(S.power(A, i), S.power(B, j))[pos[(0, 0)]] == pos[(i, j)]
    # any two t other than 1 give isomorphic groups, by a -> a, b -> b^k where s = t^k
    for t in R[1:]:
        for s in R[1:]:
            k = next(k for k in range(1, p) if pow(t, k, q) == s)
            Gs, Gt = model(q, p, s), model(q, p, t)
            assert relations_hold(Gt, Gt.a, Gt.power(Gt.b, k), q, p, s)
            assert is_isomorphism(Gs, Gt, {(i, j): (i, (k * j) % p) for (i, j) in Gs.elements})
    assert len(R) == (p if (q - 1) % p == 0 else 1)
done("grp.sylow.order-pq-presentation (twelve pairs p, q; every admissible t)")

# --- grp.sylow.order-pq: the count of groups, as the classification gives it --------------
def number_of_groups(p, q):
    return 2 if (q - 1) % p == 0 else 1


only_cyclic = [p * q for q in primerange(3, 100) for p in primerange(2, q)
               if p * q <= 100 and number_of_groups(p, q) == 1]
assert sorted(only_cyclic) == [15, 33, 35, 51, 65, 69, 77, 85, 87, 91, 95]
two_groups = [p * q for q in primerange(3, 60) for p in primerange(2, q)
              if p * q <= 60 and number_of_groups(p, q) == 2]
assert sorted(two_groups) == [6, 10, 14, 21, 22, 26, 34, 38, 39, 46, 55, 57, 58]
assert (17 - 1) % 5 != 0 and 85 == 5 * 17
done("grp.sylow.eg-orders-with-one-group (the arithmetic)")

# --- grp.sylow.eg-order-2q-dihedral and grp.classification.order-2p ------------------------
for q in [3, 5, 7, 11, 13]:
    assert roots_of_one(2, q) == [1, q - 1]                         # t^2 = 1 has only the roots 1 and -1
    assert presented_order(q, 2, q - 1) == 2 * q
    D = affine_group(q, [1, q - 1])
    assert len(set(D.elements)) == 2 * q and not D.is_abelian()
    assert D.order_census() == {1: 1, 2: q, q: q - 1}
    # these maps are the dihedral group of the q-gon as sympy builds it (a set of permutations of q points)
    assert set(D.elements) == {tuple(g.array_form) for g in DihedralGroup(q).generate()}
    r, s = affine(1, 1, q), affine(q - 1, 0, q)
    assert D.conj(s, r) == D.inverse(r)
assert set(affine_group(3, [1, 2]).elements) == set(permutations(range(3)))     # q = 3: all of S_3
done("grp.sylow.eg-order-2q-dihedral")
done("grp.classification.order-2p.proof-only-inversion-has-order-two (instances q = 3, 5, 7, 11, 13)")

# --- grp.sylow.false-presentation-with-any-t ---------------------------------------------
assert pow(2, 2, 5) == 4 and presented_order(5, 2, 2) == 2
assert pow(3, 3, 7) == 6 and presented_order(7, 3, 3) == 3
assert 3 * 3 - 5 * 1 - 1 * 3 == 1 and (2**2 - 1, 3 * 26 - 11 * 7) == (3, 1)
assert roots_of_one(2, 3) == [1, 2]                                 # order 6: every t is admissible
bad = [(p * q, p, q, t) for q in primerange(3, 14) for p in primerange(2, q)
       for t in range(1, q) if pow(t, p, q) != 1]
assert min(bad) == (10, 2, 5, 2)                                    # the smallest order with a bad t
for _, p, q, t in bad:
    assert presented_order(q, p, t) == p                            # the group collapses to order p
done("grp.sylow.false-presentation-with-any-t")

# --- grp.sylow.false-different-t-different-groups -----------------------------------------
G2, G4 = model(7, 3, 2), model(7, 3, 4)
assert G2.conj(G2.power(G2.b, 2), G2.a) == G2.power(G2.a, 4)        # b^2 a b^-2 = a^4 in G_2
assert is_isomorphism(G4, G2, {(i, j): (i, (2 * j) % 3) for (i, j) in G4.elements})
done("grp.sylow.false-different-t-different-groups")

# --- grp.sylow.false-same-group-for-composite-exponent -------------------------------------
assert [t for t in range(1, 5) if pow(t, 4, 5) == 1] == [1, 2, 3, 4]
H4, H2 = model(5, 4, 4), model(5, 4, 2)
assert presented_order(5, 4, 4) == presented_order(5, 4, 2) == 20
assert H4.is_group() and H2.is_group() and not H4.is_abelian() and not H2.is_abelian()
assert sorted(H4.centre()) == [(0, 0), (0, 2)] and H2.centre() == [(0, 0)]
assert is_isomorphism(model(5, 4, 3), H2, {(i, j): (i, (3 * j) % 4) for (i, j) in H2.elements})  # t = 3 = 2^3


def mult_order(t, m):
    return next(k for k in range(1, m + 1) if pow(t, k, m) == 1)


assert mult_order(2, 5) == mult_order(3, 5) == 4 and mult_order(4, 5) == 2      # the witness t = 4 has order 2
# the "order n" version survives for a prime modulus q and any n >= 2: any two t of order n give
# isomorphic groups, by (i, j) -> (i, k j) where s = t^k with k coprime to n
for q in primerange(3, 20):
    for n in divisors(q - 1):
        if n < 2:
            continue
        of_order_n = [t for t in range(2, q) if mult_order(t, q) == n]
        assert of_order_n
        for t in of_order_n:
            Gt = model(q, n, t)
            for s_ in of_order_n:
                k = next(k for k in range(1, n) if gcd(k, n) == 1 and pow(t, k, q) == s_)
                Gs = model(q, n, s_)
                if q * n <= 60:
                    assert is_isomorphism(Gs, Gt, {(i, j): (i, (k * j) % n) for (i, j) in Gs.elements})
# with a prime modulus m and a composite exponent n, order 20 is the first where two t other than 1 exist
for m in primerange(2, 20):
    for n in range(4, 20):
        if not isprime(n) and m * n < 20:
            assert len([t for t in range(2, m) if pow(t, n, m) == 1]) <= 1
done("grp.sylow.false-same-group-for-composite-exponent")

# --- grp.sylow.false-same-group-for-composite-modulus --------------------------------------
assert [t for t in range(1, 8) if pow(t, 2, 8) == 1] == [1, 3, 5, 7]
involutions = {}
for t in (3, 5, 7):
    K = model(8, 2, t)
    assert K.is_group() and presented_order(8, 2, t) == 16 and not K.is_abelian()
    involutions[t] = K.order_census()[2]
assert involutions == {3: 5, 5: 3, 7: 9}
for m in range(2, 8):                                               # no smaller modulus has two such t
    assert len([t for t in range(2, m) if pow(t, 2, m) == 1]) <= 1
done("grp.sylow.false-same-group-for-composite-modulus")

# --- grp.sylow.false-order-p-squared-is-cyclic, grp.sylow.false-divisibility-forces-non-abelian ---
V4 = Group(list(product(range(2), repeat=2)), lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2), (0, 0))
assert V4.is_group() and V4.order_census() == {1: 1, 2: 3}          # order 4 = 2 x 2, no element of order 4
assert (2 - 1) % 2 != 0
C6 = model(3, 2, 1)
assert C6.is_abelian() and 6 in C6.order_census() and (3 - 1) % 2 == 0
S3 = model(3, 2, 2)                                                 # p = 3 > q = 2: 3 does not divide 1, S_3 not cyclic
assert (2 - 1) % 3 != 0 and len(S3.elements) == 6 and not S3.is_abelian()
done("grp.sylow.false-order-p-squared-is-cyclic")
done("grp.sylow.false-divisibility-forces-non-abelian")

# --- exercises -----------------------------------------------------------------------
# 01
answers = {15: 1, 21: 2, 22: 2, 33: 1, 35: 1, 39: 2, 55: 2, 77: 1, 85: 1, 91: 1, 93: 2}
for order, count in answers.items():
    p, q = sorted(d for d in divisors(order) if isprime(d))
    assert p * q == order and number_of_groups(p, q) == count
done("x.grp.sylow.order-pq.01")

# 02
assert roots_of_one(3, 13) == [1, 3, 9] and roots_of_one(5, 11) == [1, 3, 4, 5, 9]
assert roots_of_one(5, 31) == [1, 2, 4, 8, 16]
assert presented_order(13, 3, 3) == 39 and presented_order(11, 5, 3) == 55 and presented_order(31, 5, 2) == 155
done("x.grp.sylow.order-pq.02")

# 03
G55 = model(11, 5, 3)
assert not G55.is_abelian() and G55.order_census() == {1: 1, 11: 10, 5: 44}
assert len(G55.cyclic_subgroups_of_order(5)) == 11 and len(G55.cyclic_subgroups_of_order(11)) == 1
# every subgroup is generated by at most two elements; count them all
subgroups55 = {G55.generated([x, y]) for x in G55.elements for y in G55.elements}
assert sorted(len(H) for H in subgroups55) == [1] + [5] * 11 + [11, 55]
assert len(subgroups55) == 14
for p, q in [(2, 3), (2, 5), (3, 7)]:
    G = model(q, p, roots_of_one(p, q)[1])
    assert len({G.generated([x, y]) for x in G.elements for y in G.elements}) == q + 3
done("x.grp.sylow.order-pq.03")

# 04
assert number_of_groups(5, 17) == 1 and number_of_groups(3, 13) == 2 and number_of_groups(3, 7) == 2
assert C6.is_abelian()
for q in [3, 5, 7, 11, 13]:
    assert model(q, 2, q - 1).order_census()[2] == q and model(q, 2, 1).order_census()[2] == 1
G21 = model(7, 3, 2)
assert len(G21.cyclic_subgroups_of_order(3)) == 7       # the non-abelian group of order 21 has no normal subgroup of order 3
done("x.grp.sylow.order-pq.04")

# 05
def sign(perm):
    seen, s = set(), 1
    for i in range(len(perm)):
        if i not in seen:
            length, j = 0, i
            while j not in seen:
                seen.add(j)
                j, length = perm[j], length + 1
            if length % 2 == 0:
                s = -s
    return s


A5 = Group([g for g in permutations(range(5)) if sign(g) == 1], compose, tuple(range(5)))
assert len(A5.elements) == 60 and A5.order_census() == {1: 1, 2: 15, 3: 20, 5: 24}
threes5 = [x for x in A5.elements if A5.order_of(x) == 3]
fives5 = [x for x in A5.elements if A5.order_of(x) == 5]
# a subgroup of order 15 would be generated by an element of order 3 and one of order 5
assert all(len(A5.generated([x, y])) != 15 for x in threes5 for y in fives5)
assert {len(A5.generated([x, y])) for x in threes5 for y in fives5} == {60}
assert all(len(A5.generated([x, y])) != 15 for x in A5.elements for y in A5.elements)
assert 60 // 15 == 4 and 24 % 60 != 0


def cycle_types(n, largest=None):
    """Partitions of n."""
    largest = n if largest is None else largest
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in cycle_types(n - k, k):
            yield (k,) + rest


def element_orders(n):
    return {lcm(*t) for t in cycle_types(n)}


assert 15 in element_orders(8) and 15 not in element_orders(7) and lcm(3, 5) == 15
done("x.grp.sylow.order-pq.05")

# 06
odd_below_21 = list(range(1, 21, 2))
assert all(n == 1 or isprime(n) or n in (9, 15) for n in odd_below_21) and 9 == 3 * 3 and (5 - 1) % 3 != 0
assert not model(7, 3, 2).is_abelian()
done("x.grp.sylow.order-pq.06 (the list of odd orders and the witness only)")

# 08
G4m = model(7, 3, 4)
c, d = G4m.a, G4m.b
outside = [x for x in G4m.elements if x[1] != 0]
assert all(G4m.order_of(x) == 3 for x in outside) and len(outside) == 14
for mm in range(7):
    for i in range(1, 7):
        assert G4m.conj(G4m.mul(G4m.power(c, mm), d), G4m.power(c, i)) == G4m.power(c, 4 * i)
        assert G4m.conj(G4m.mul(G4m.power(c, mm), G4m.power(d, 2)), G4m.power(c, i)) == G4m.power(c, 2 * i)
assert pow(4, 2, 7) == 2
done("x.grp.sylow.order-pq.08")

# 10
assert 3**3 == 27 and 3 * 26 - 11 * 7 == 1 and presented_order(7, 3, 3) == 3
assert 26 * (-4) + 7 * 15 == 1 and gcd(26, 7) == 1                 # the other filling, and the gcd argument
done("x.grp.sylow.order-pq.10")

# 11
assert [pow(3, k, 11) for k in range(1, 5)] == [3, 9, 5, 4]
G5, G3 = model(11, 5, 5), model(11, 5, 3)
assert G3.conj(G3.power(G3.b, 3), G3.a) == G3.power(G3.a, 5)
assert is_isomorphism(G5, G3, {(i, j): (i, (3 * j) % 5) for (i, j) in G5.elements})
assert not is_isomorphism(G5, G3, {(i, j): (i, j) for (i, j) in G5.elements})     # c -> a, d -> b is not one
done("x.grp.sylow.order-pq.11")

# 12
for p, q in PAIRS_WITH_TWO:
    G = model(q, p, roots_of_one(p, q)[1])
    assert G.centre() == [G.e]
    sizes = sorted(len(c) for c in G.classes())
    assert sizes == [1] + [p] * ((q - 1) // p) + [q] * (p - 1)
    assert len(sizes) == 1 + (q - 1) // p + (p - 1)
    commutators = {G.mul(G.mul(x, y), G.mul(G.inverse(x), G.inverse(y))) for x in G.elements for y in G.elements}
    assert G.generated(commutators) == frozenset((i, 0) for i in range(q))
assert 1 + (7 - 1) // 3 + (3 - 1) == 5
done("x.grp.sylow.order-pq.12 (seven pairs p, q)")

# 13
for p, q in [(2, 3), (3, 5), (2, 5), (3, 7), (2, 7), (5, 7)]:
    n = min(n for n in range(1, 16) if p * q in element_orders(n))
    assert n == p + q
    assert min(n for n in range(1, 16) if q in element_orders(n)) == q
assert min(n for n in range(1, 16) if 21 in element_orders(n)) == 10
done("x.grp.sylow.order-pq.13 (six pairs p, q)")

# 14
assert [presented_order(*x) for x in [(7, 3, 2), (7, 3, 3), (9, 2, 4), (15, 2, 4), (12, 2, 5), (10, 4, 3)]] == \
    [21, 3, 6, 30, 24, 40]
for m in range(1, 12):
    for n in range(1, 6):
        for t in range(0, m + 1):
            assert presented_order(m, n, t) == n * gcd(m, t**n - 1)
done("x.grp.sylow.order-pq.14 (the six orders asked for; the formula for m < 12, n < 6)")

# 15
for q in [5, 7, 11, 13]:
    full = affine_group(q, range(1, q))
    assert len(set(full.elements)) == q * (q - 1) and full.is_group() if q < 11 else True
    assert len(full.cyclic_subgroups_of_order(q)) == 1
    for p in primerange(2, q):
        if (q - 1) % p == 0:
            q_elements = [x for x in full.elements if full.order_of(x) == q]
            p_elements = [x for x in full.elements if full.order_of(x) == p]
            found = {full.generated([q_elements[0], y]) for y in p_elements}
            found = {H for H in found if len(H) == p * q}
            assert found == {frozenset(affine_group(q, roots_of_one(p, q)).elements)}
done("x.grp.sylow.order-pq.15 (q = 5, 7, 11, 13)")

# 16
for p, q in [(2, 3), (2, 5), (3, 7), (2, 7), (5, 11)]:
    t = roots_of_one(p, q)[1]
    G = model(q, p, t)
    count = 0
    for x in G.elements:
        if G.order_of(x) != q:
            continue
        for y in G.elements:
            if G.order_of(y) != p or G.conj(y, x) != G.power(x, t):
                continue
            f = {(i, j): G.mul(G.power(x, i), G.power(y, j)) for (i, j) in G.elements}
            if (q, p) == (11, 5) or is_isomorphism(G, G, f):
                count += 1
    assert count == q * (q - 1)
    # every bijective homomorphism arises so: count all of them directly for the two smallest groups
    if p * q <= 10:
        autos = 0
        for x in G.elements:
            for y in G.elements:
                f = {(i, j): G.mul(G.power(x, i), G.power(y, j)) for (i, j) in G.elements}
                if len(set(f.values())) == p * q and is_isomorphism(G, G, f):
                    autos += 1
        assert autos == q * (q - 1)
done("x.grp.sylow.order-pq.16 (five pairs p, q)")

# 17
for q in primerange(3, 60):
    for p in primerange(2, 60):
        if p != q:
            assert len(roots_of_one(p, q)) == (p if (q - 1) % p == 0 else 1)
done("x.grp.sylow.order-pq.17 (all primes p, q < 60)")
