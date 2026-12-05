"""Checks of the concrete claims in 07-invariant-factors.md.

Run from the cluster directory: python3 checks/invariant_factors.py
Needs sympy (pip install sympy).

Groups are modelled directly: a product C_{n_1} x ... x C_{n_k} as tuples of residues (written
additively here), the units modulo n as residues, S_3 as permutation tuples. An isomorphism from
C_{n_1} x ... x C_{n_k} to a group is found by a backtracking search for images of the standard
generators and then verified: each image is killed by the order of its factor (so the map is a well
defined homomorphism, the target being abelian) and the image of the map has as many elements as the
source (so it is bijective). Non-isomorphism is shown by a count that every isomorphism preserves.
Counts of groups are compared with direct enumerations of divisor chains and of lists of prime powers,
which do not use partitions.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd, lcm, log, prod

from sympy import factorint, totient, divisors
from sympy.functions.combinatorial.numbers import partition
from sympy.utilities.iterables import partitions as sym_partitions


def P(a):
    return int(partition(a))


def done(unit, note=""):
    print("ok", unit + (f" ({note})" if note else ""))


# ---------------------------------------------------------------------------
# Finite abelian groups given by elements, an operation and an identity.

class Group:
    def __init__(self, elems, op, zero):
        self.elems = list(elems)
        self.op = op
        self.zero = zero

    def mult(self, k, g):
        out = self.zero
        for _ in range(k):
            out = self.op(out, g)
        return out

    def order(self, g):
        k, x = 1, g
        while x != self.zero:
            x, k = self.op(x, g), k + 1
        return k

    def generated(self, gens):
        s = {self.zero}
        frontier = [self.zero]
        while frontier:
            new = []
            for a in frontier:
                for g in gens:
                    b = self.op(a, g)
                    if b not in s:
                        s.add(b)
                        new.append(b)
            frontier = new
        return s

    def order_stats(self):
        return Counter(self.order(g) for g in self.elems)

    def killed(self, m):
        """|G[m]|, the number of solutions of x^m = e (g^m = e exactly when the order of g divides m)."""
        if not hasattr(self, "_orders"):
            self._orders = [self.order(g) for g in self.elems]
        return sum(1 for k in self._orders if m % k == 0)

    def exponent(self):
        return reduce(lcm, (self.order(g) for g in self.elems), 1)


def cyc(*orders):
    """C_{n_1} x ... x C_{n_k}, written additively as tuples of residues."""
    orders = tuple(orders)
    elems = list(product(*[range(n) for n in orders]))
    op = lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, orders))
    return Group(elems, op, tuple(0 for _ in orders))


def units(n):
    elems = [a for a in range(1, n) if gcd(a, n) == 1] if n > 1 else [0]
    return Group(elems, lambda a, b: a * b % n, 1 % n)


def find_iso(orders, target):
    """Images in `target` of the generators of C_{n_1} x ... x C_{n_k} that give an isomorphism, or None."""
    if prod(orders) != len(target.elems):
        return None
    by_order = {}
    for g in target.elems:
        by_order.setdefault(target.order(g), []).append(g)

    def extend(chosen, sub):
        i = len(chosen)
        if i == len(orders):
            return chosen
        want = len(sub) * orders[i]
        for g in by_order.get(orders[i], []):
            new = target.generated(list(sub) + [g])
            if len(new) == want:
                got = extend(chosen + [g], new)
                if got is not None:
                    return got
        return None

    return extend([], {target.zero})


def verify_iso(orders, target, images):
    assert all(target.mult(n, g) == target.zero for n, g in zip(orders, images))
    image = set()
    for ks in product(*[range(n) for n in orders]):
        x = target.zero
        for k, g in zip(ks, images):
            x = target.op(x, target.mult(k, g))
        image.add(x)
    assert len(image) == len(target.elems) == prod(orders)


def isomorphic(orders, target):
    images = find_iso(list(orders), target)
    if images is None:
        return False
    verify_iso(list(orders), target, images)
    return True


def assert_iso(src, tgt):
    """C_src is isomorphic to C_tgt, by an explicit verified isomorphism."""
    assert isomorphic(src, cyc(*tgt)), (src, tgt)


def least_generators(g, upto=6):
    n = len(g.elems)
    for r in range(0, upto):
        for tup in combinations(g.elems, r):
            if len(g.generated(list(tup))) == n:
                return r
    raise AssertionError("more generators needed than searched")


# ---------------------------------------------------------------------------
# Lists: prime powers and divisor chains, by direct search and by the recipe of part 3.

def prime_power_list(chain):
    out = []
    for d in chain:
        out += [p ** a for p, a in factorint(d).items()]
    return sorted(out)


def chain_from_list(lst):
    """Part 3 of the theorem: the j-th largest invariant factor collects the j-th largest power of each prime."""
    by_p = {}
    for q in lst:
        (p, a), = factorint(q).items()
        by_p.setdefault(p, []).append(a)
    r = max((len(v) for v in by_p.values()), default=0)
    d = [1] * r
    for p, exps in by_p.items():
        for j, a in enumerate(sorted(exps, reverse=True)):
            d[r - 1 - j] *= p ** a
    return tuple(d)


def chains(n, smallest=2):
    """All divisor chains d_1 | d_2 | ... | d_k with d_1 > 1 and product n, by direct search."""
    if n == 1:
        return [()]
    out = []
    for d in range(smallest, n + 1):
        if n % d == 0:
            for rest in chains(n // d, d):
                if not rest or rest[0] % d == 0:
                    out.append((d,) + rest)
    return out


def prime_power_lists(n):
    """All multisets of prime powers > 1 with product n, by direct search."""
    pps = sorted(q for q in range(2, n + 1) if n % q == 0 and len(factorint(q)) == 1)

    def go(m, start):
        if m == 1:
            return [()]
        out = []
        for i in range(start, len(pps)):
            q = pps[i]
            if m % q == 0:
                out += [(q,) + rest for rest in go(m // q, i)]
        return out

    return go(n, 0)


def factorisations(n, smallest=2):
    if n == 1:
        return [()]
    out = []
    for d in range(smallest, n + 1):
        if n % d == 0:
            out += [(d,) + rest for rest in factorisations(n // d, d)]
    return out


def N(n):
    """Number of abelian groups of order n, by the formula of the lesson."""
    return prod(P(e) for e in factorint(n).values())


def chain_killed(chain, m):
    return prod(gcd(m, d) for d in chain)


# Memoised chains for repeated use.
_chains = {}


def ch(n):
    if n not in _chains:
        _chains[n] = chains(n)
    return _chains[n]


# ===========================================================================

# --- grp.abelian.pair-order-8-and-order-72 -----------------------------------------
g8 = [(8,), (4, 2), (2, 2, 2)]
assert sorted(tuple(sorted(c)) for c in prime_power_lists(8)) == sorted(tuple(sorted(c)) for c in g8)
assert [cyc(*o).killed(2) for o in g8] == [2, 4, 8]
assert P(3) == 3 and N(8) == 3
assert len(prime_power_lists(72)) == 6 == 3 * 2 and N(72) == 6
assert len(prime_power_lists(9)) == 2
assert_iso((2, 4, 3, 9), (6, 36))
assert_iso((2, 4, 3, 9), (12, 18))
assert 36 % 6 == 0 and 18 % 12 != 0
G = cyc(6, 36)
assert all(G.mult(36, x) == G.zero for x in G.elems) and G.order((0, 1)) == 36
assert max(cyc(12, 18).order(x) for x in cyc(12, 18).elems) == 36 == lcm(12, 18)
done("grp.abelian.pair-order-8-and-order-72")

# --- grp.abelian.invariant-factors (instances only; the unit is not marked script) -----
for n in [64, 72, 240, 360]:
    for c in ch(n):
        assert chain_from_list(prime_power_list(c)) == c
        assert prod(c) == n
for n in range(1, 400):
    cs, ls = ch(n), prime_power_lists(n)
    assert sorted(tuple(prime_power_list(c)) for c in cs) == sorted(tuple(sorted(l)) for l in ls)
    assert sorted(chain_from_list(l) for l in ls) == sorted(cs)
for lst in prime_power_lists(72) + prime_power_lists(48) + prime_power_lists(60):
    assert_iso(tuple(lst), chain_from_list(lst))
for c in ch(72) + ch(240) + ch(64):
    g = cyc(*c)
    assert g.exponent() == c[-1] and prod(c) == len(g.elems)  # part 4: product is |G|, last term exp
    # Proof B: r is the largest log_n |G[n]| and d_1 the largest n with |G[n]| = n^r
    r = len(c)
    assert all(g.killed(n) <= n ** r for n in range(2, 80))
    assert max(n for n in range(2, prod(c) + 1) if g.killed(n) == n ** r) == c[0]
done("grp.abelian.invariant-factors", "instances: chains and lists for n < 400; exponent and Proof B's reading of r, d_1")

# --- grp.abelian.lift-cosets-mod-exponent-element (the witness in the remark) --------
C4 = cyc(4)
coset = {(1,), (3,)}  # g<u> with g = 1, u = g^2 = 2 (additively)
assert {C4.op((1,), x) for x in [(0,), (2,)]} == coset
assert all(C4.order(x) == 4 for x in coset)
for c in ch(72) + ch(48):  # instances of the lemma: every coset of <u>, |u| = exponent, lifts
    g = cyc(*c)
    u = tuple([0] * (len(c) - 1) + [1])
    U = g.generated([u])
    for b in g.elems:
        cos = {g.op(b, x) for x in U}
        n = next(k for k in range(1, 10 ** 4) if g.mult(k, b) in U)
        assert c[-1] % n == 0 and any(g.order(x) == n for x in cos)
done("grp.abelian.lift-cosets-mod-exponent-element", "remark's witness; lemma on instances")

# --- grp.abelian.number-of-abelian-groups ------------------------------------------------
assert [P(a) for a in range(0, 9)] == [1, 1, 2, 3, 5, 7, 11, 15, 22]
for n in range(1, 1200):
    assert len(ch(n)) == N(n)
for n in range(1, 400):
    assert len(prime_power_lists(n)) == N(n)
for m in range(1, 80):
    for n in range(1, 80):
        if gcd(m, n) == 1:
            assert N(m * n) == N(m) * N(n)
for a in range(1, 7):
    assert len({N(p ** a) for p in [2, 3, 5, 7]}) == 1
done("grp.abelian.number-of-abelian-groups", "chains counted directly for n < 1200, lists for n < 400")

# --- grp.abelian.all-abelian-groups-of-order-n-cyclic (instances) ---------------------------
for n in range(1, 2000):
    squarefree = all(e == 1 for e in factorint(n).values())
    assert (N(n) == 1) == squarefree
for n in [4, 8, 12, 18, 50, 72]:
    p = next(p for p, e in factorint(n).items() if e >= 2)
    g = cyc(p, n // p)
    assert all(g.mult(n // p, x) == g.zero for x in g.elems)
done("grp.abelian.all-abelian-groups-of-order-n-cyclic", "instances, n < 2000")

# --- grp.abelian.generators-and-invariant-factors (instances) -------------------------------
for c in [(), (6,), (2, 2), (2, 6), (3, 3), (2, 4), (2, 2, 2), (2, 2, 4), (3, 6), (2, 12), (2, 2, 2, 2)]:
    g = cyc(*c)
    assert least_generators(g) == len(c)
    for p in [2, 3, 5]:
        cp = sum(1 for d in c if d % p == 0)
        assert g.killed(p) == p ** cp and cp <= len(c)
        assert (cp == len(c)) == (len(c) == 0 or c[0] % p == 0)
done("grp.abelian.generators-and-invariant-factors", "instances")

# --- grp.abelian.converse-of-lagrange.proof-from-cyclic-factors ------------------------------


def split(d, ns):
    parts, rest = [], d
    for m in ns:
        t = gcd(rest, m)
        parts.append(t)
        rest //= t
    return parts, rest


for n in [36, 48, 216]:
    for c in ch(n):
        for d in divisors(n):
            parts, rest = split(d, c)
            assert rest == 1 and prod(parts) == d and all(m % t == 0 for t, m in zip(parts, c))
assert split(24, (6, 36)) == ([6, 4], 1)
assert split(1, ()) == ([], 1) and prod([]) == 1  # the case k = 0 of the splitting (round 1, objection 5)
G = cyc(6, 36)
H = G.generated([(1, 0), (0, 9)])  # C_6 times the subgroup of order 4 of C_36
assert len(H) == 24
done("grp.abelian.converse-of-lagrange.proof-from-cyclic-factors")

# --- grp.abelian.exponent.proof-from-invariant-factors (instances; not marked script) --------
for c in ch(36) + ch(48):
    g = cyc(*c)
    assert g.order(tuple([0] * (len(c) - 1) + [1])) == c[-1]
    assert all(g.mult(c[-1], x) == g.zero for x in g.elems)
    assert g.exponent() == c[-1] == max(g.order(x) for x in g.elems)  # exp(G) = d_r = m(G)
assert cyc().exponent() == 1  # the trivial group
done("grp.abelian.exponent.proof-from-invariant-factors", "instances")

# --- grp.abelian.finite-subgroup-of-field-cyclic.proof-from-invariant-factors (instances) ----
for n in [36, 48, 72]:
    for c in ch(n):
        if len(c) >= 2:
            assert cyc(*c).killed(c[0]) == c[0] ** len(c) > c[0]
for q in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
    assert isomorphic((q - 1,), units(q))
done("grp.abelian.finite-subgroup-of-field-cyclic.proof-from-invariant-factors", "instances")

# --- grp.abelian.eg-order-72 ----------------------------------------------------------------
table72 = [  # (elementary divisors, invariant factors, exponent, d(G), |G[2]|, |G[3]|)
    ((8, 9), (72,), 72, 1, 2, 3),
    ((8, 3, 3), (3, 24), 24, 2, 2, 9),
    ((4, 2, 9), (2, 36), 36, 2, 4, 3),
    ((4, 2, 3, 3), (6, 12), 12, 2, 4, 9),
    ((2, 2, 2, 9), (2, 2, 18), 18, 3, 8, 3),
    ((2, 2, 2, 3, 3), (2, 6, 6), 6, 3, 8, 9),
]
assert sorted(tuple(sorted(e)) for e, *_ in table72) == sorted(tuple(sorted(l)) for l in prime_power_lists(72))
assert sorted(inv for _, inv, *_ in table72) == sorted(ch(72))
for el, inv, ex, dg, k2, k3 in table72:
    assert chain_from_list(el) == inv and prime_power_list(inv) == sorted(el)
    assert_iso(el, inv)
    g = cyc(*inv)
    assert g.exponent() == ex and g.killed(2) == k2 and g.killed(3) == k3
    assert least_generators(g) == dg
assert len({(k2, k3) for *_, k2, k3 in table72}) == 6
assert sorted(ex for _, _, ex, *_ in table72) == [d for d in divisors(72) if d % 6 == 0]
done("grp.abelian.eg-order-72")

# --- grp.abelian.eg-order-16 ----------------------------------------------------------------
cands = divisors(2 ** 5 * 3 * 5 * 17)
assert sorted(n for n in cands if totient(n) == 16) == [17, 32, 34, 40, 48, 60]
assert sorted(n for n in range(1, 20000) if totient(n) == 16) == [17, 32, 34, 40, 48, 60]
assert [totient(2 ** a) for a in range(0, 7)] == [1, 1, 2, 4, 8, 16, 32]
assert [totient(m) for m in [1, 3, 5, 15, 17, 51, 85, 255]] == [1, 2, 4, 8, 16, 32, 64, 128]
roots = {17: [1, 16], 34: [1, 33], 32: [1, 15, 17, 31], 40: [1, 9, 11, 19, 21, 29, 31, 39],
         48: [1, 7, 17, 23, 25, 31, 41, 47], 60: [1, 11, 19, 29, 31, 41, 49, 59]}
groups16 = {17: (16,), 34: (16,), 32: (2, 8), 40: (2, 2, 4), 48: (2, 2, 4), 60: (2, 2, 4)}
for n, rs in roots.items():
    assert [x for x in range(1, n) if gcd(x, n) == 1 and x * x % n == 1] == rs
    assert isomorphic(groups16[n], units(n))
assert pow(3, 4, 32) == 17 and pow(3, 8, 32) == 1 and units(32).order(3) == 8
assert 289 % 32 == 1
assert not any(isomorphic(c, units(n)) for n in groups16 for c in [(4, 4), (2, 2, 2, 2)])
done("grp.abelian.eg-order-16")

# --- grp.abelian.eg-order-540 ---------------------------------------------------------------
assert sorted(prime_power_list((6, 90))) == [2, 2, 3, 5, 9] == sorted(prime_power_list((18, 30)))
assert sorted(prime_power_list((10, 54))) == [2, 2, 5, 27]
assert chain_from_list(prime_power_list((6, 90))) == (6, 90)
assert chain_from_list(prime_power_list((18, 30))) == (6, 90)
assert chain_from_list(prime_power_list((10, 54))) == (2, 270)
assert_iso((18, 30), (6, 90))
assert_iso((10, 54), (2, 270))
G1, G3 = cyc(6, 90), cyc(10, 54)
assert G1.killed(3) == 9 and G3.killed(3) == 3
assert (G1.killed(3) - 1) // 2 == 4 and (G3.killed(3) - 1) // 2 == 1
done("grp.abelian.eg-order-540")

# --- grp.abelian.false-different-lists-different-groups -------------------------------------
assert_iso((2, 3), (6,))
assert cyc(2, 3).order((1, 1)) == 6
assert_iso((4, 6), (2, 12))
assert sorted(prime_power_list((4, 6))) == [2, 3, 4] == sorted(prime_power_list((2, 12)))
done("grp.abelian.false-different-lists-different-groups")

# --- grp.abelian.false-number-of-factors-is-number-of-primes ---------------------------------
assert chain_from_list(prime_power_list((6,))) == (6,) and len(factorint(6)) == 2
assert chain_from_list([2, 2]) == (2, 2) and len(factorint(4)) == 1
assert least_generators(cyc(6)) == 1 and least_generators(cyc(2, 2)) == 2
done("grp.abelian.false-number-of-factors-is-number-of-primes")

# --- grp.abelian.false-count-is-factorisations ----------------------------------------------
assert factorisations(6) == [(2, 3), (6,)] and N(6) == 1
assert min(n for n in range(1, 200) if len(factorisations(n)) != N(n)) == 6
for q in [2, 4, 8, 16, 32, 64, 27, 81, 125]:
    assert len(factorisations(q)) == N(q)
done("grp.abelian.false-count-is-factorisations")

# --- grp.abelian.false-squarefree-order-cyclic-nonabelian ------------------------------------


def perm_from_cycles(cycles, n=3):
    """Points numbered 1..n in the lesson, 0..n-1 here."""
    img = list(range(n))
    for cy in cycles:
        for i, a in enumerate(cy):
            img[a - 1] = cy[(i + 1) % len(cy)] - 1
    return tuple(img)


compose = lambda s, t: tuple(s[t[i]] for i in range(len(t)))  # s after t: (s t)(i) = s(t(i))
s3 = Group(list(permutations(range(3))), compose, (0, 1, 2))
t12, t13, t23 = perm_from_cycles([(1, 2)]), perm_from_cycles([(1, 3)]), perm_from_cycles([(2, 3)])
c123, c132 = perm_from_cycles([(1, 2, 3)]), perm_from_cycles([(1, 3, 2)])
assert compose(t12, t13) == c132 and compose(t13, t12) == c123
assert compose(t12, c123) == t23 and s3.order(t23) == 2
assert sorted(set(s3.order(x) for x in s3.elems)) == [1, 2, 3]
assert len(s3.elems) == 6 and all(e == 1 for e in factorint(6).values())
done("grp.abelian.false-squarefree-order-cyclic-nonabelian")

# --- grp.abelian.false-order-exponent-and-rank-determine -------------------------------------
first = None
for n in range(1, 400):
    seen = {}
    for c in ch(n):
        seen.setdefault((c[-1] if c else 1, len(c)), []).append(c)
    clash = [v for v in seen.values() if len(v) > 1]
    if clash:
        first = (n, clash)
        break
assert first == (128, [[(2, 8, 8), (4, 4, 8)]])
A, B = cyc(2, 8, 8), cyc(4, 4, 8)
assert len(A.elems) == len(B.elems) == 128 and A.exponent() == B.exponent() == 8
assert A.killed(4) == 32 and B.killed(4) == 64
for g in (A, B):  # no two elements generate; the three coordinate generators do
    assert all(len(g.generated([x, y])) < 128 for x, y in combinations(g.elems, 2))
    assert len(g.generated([(1, 0, 0), (0, 1, 0), (0, 0, 1)])) == 128


def parts(e):
    return [sorted([k for k, v in q.items() for _ in range(v)], reverse=True) for q in sym_partitions(e)]


for e in range(1, 7):
    for x, y in combinations(parts(e), 2):
        assert not (x[0] == y[0] and len(x) == len(y))
assert sorted([x for x in parts(7) if x[0] == 3 and len(x) == 3]) == [[3, 2, 2], [3, 3, 1]]
for n in [36, 72, 100, 200]:  # with r <= 2, order and exponent fix the chain
    small = [c for c in ch(n) if len(c) <= 2]
    assert len({(c[-1], len(c)) for c in small}) == len(small)
done("grp.abelian.false-order-exponent-and-rank-determine", "chains of every n < 400")

# --- x.grp.abelian.invariant-factors.01 (order 16) ------------------------------------------
ans16 = [(16,), (2, 8), (4, 4), (2, 2, 4), (2, 2, 2, 2)]
assert sorted(ans16) == sorted(ch(16)) and N(16) == P(4) == 5
assert [cyc(*c).killed(2) for c in ans16] == [2, 4, 4, 8, 16]
assert cyc(2, 8).exponent() == 8 and cyc(4, 4).exponent() == 4
assert len({tuple(sorted(cyc(*c).order_stats().items())) for c in ans16}) == 5
done("x.grp.abelian.invariant-factors.01")

# --- x.grp.abelian.invariant-factors.02 (conversions) -----------------------------------------
assert prime_power_list((12, 18)) == [2, 3, 4, 9] and chain_from_list([4, 3, 2, 9]) == (6, 36)
assert_iso((12, 18), (6, 36))
assert prime_power_list((6, 10, 15)) == [2, 2, 3, 3, 5, 5] and chain_from_list([2, 3, 2, 5, 3, 5]) == (30, 30)
assert_iso((6, 10, 15), (30, 30))
assert chain_from_list([2, 4, 3, 3, 9, 5]) == (3, 6, 180)
# an explicit isomorphism C_2 x C_4 x C_3 x C_3 x C_9 x C_5 -> C_3 x C_6 x C_180, verified
verify_iso([2, 4, 3, 3, 9, 5], cyc(3, 6, 180), [(0, 3, 0), (0, 0, 45), (1, 0, 0), (0, 2, 0), (0, 0, 20), (0, 0, 36)])
assert prime_power_list((2, 6, 36)) == [2, 2, 3, 4, 9]
done("x.grp.abelian.invariant-factors.02")

# --- x.grp.abelian.invariant-factors.04 (true or false) ---------------------------------------
assert_iso((4, 6), (2, 12))
assert chain_from_list(prime_power_list((4, 18))) == (2, 36) and chain_from_list(prime_power_list((6, 12))) == (6, 12)
assert cyc(4, 18).killed(3) == 3 and cyc(6, 12).killed(3) == 9
assert chain_from_list(prime_power_list((6, 6))) == (6, 6) and chain_from_list([2, 2, 9]) == (2, 18)
assert cyc(6, 6).exponent() == 6 and cyc(2, 2, 9).order((0, 0, 1)) == 9
assert_iso((10, 15), (5, 30))
done("x.grp.abelian.invariant-factors.04")

# --- x.grp.abelian.invariant-factors.05 (order 540) -------------------------------------------
table540 = [  # (2-part, 3-part, invariant factors, exponent, d(G))
    ((4,), (27,), (540,), 540, 1), ((4,), (9, 3), (3, 180), 180, 2), ((4,), (3, 3, 3), (3, 3, 60), 60, 3),
    ((2, 2), (27,), (2, 270), 270, 2), ((2, 2), (9, 3), (6, 90), 90, 2), ((2, 2), (3, 3, 3), (3, 6, 30), 30, 3)]
assert 540 == 2 ** 2 * 3 ** 3 * 5 and N(540) == 2 * 3 * 1 == 6
assert sorted(c for _, _, c, _, _ in table540) == sorted(ch(540))
for two, three, inv, ex, dg in table540:
    assert chain_from_list(two + three + (5,)) == inv
    assert_iso(two + three + (5,), inv)
    assert inv[-1] == ex and len(inv) == dg and cyc(*inv).exponent() == ex
# "an element of order 4 and generated by two elements" means d(G) <= 2 (round 1, objection 1)
with_4_and_2 = [inv for two, _, inv, _, dg in table540 if 4 in two and dg <= 2]
assert with_4_and_2 == [(540,), (3, 180)]
assert [dg for two, _, _, _, dg in table540 if 4 in two] == [1, 2, 3]
assert all(least_generators(cyc(*inv)) == dg for _, _, inv, _, dg in table540 if dg <= 2)
assert all((cyc(*inv).order_stats()[4] > 0) == (4 in two) for two, _, inv, _, _ in table540)
done("x.grp.abelian.invariant-factors.05")

# --- x.grp.abelian.invariant-factors.06 (find the flaw) ---------------------------------------
assert_iso((4, 3), (12,))
assert_iso((4, 1), (4,))
for n in [12, 18, 20, 45, 72]:
    p = next(p for p, e in factorint(n).items() if e >= 2)
    g = cyc(p, n // p)
    assert max(g.order(x) for x in g.elems) < n
done("x.grp.abelian.invariant-factors.06")

# --- x.grp.abelian.invariant-factors.07 (units modulo 63, 100, 105) ----------------------------
assert units(9).order(2) == 6 and pow(2, 2, 9) != 1 and pow(2, 3, 9) != 1
assert pow(2, 4, 25) == 16 and pow(2, 10, 25) == 24 and units(25).order(2) == 20
assert sorted(units(4).elems) == [1, 3]
assert isomorphic((6, 6), units(63)) and chain_from_list([2, 3, 2, 3]) == (6, 6)
assert isomorphic((2, 20), units(100))
assert chain_from_list([2, 4, 2, 3]) == (2, 2, 12) and isomorphic((2, 2, 12), units(105))
assert [least_generators(units(n)) for n in [63, 100, 105]] == [2, 2, 3]
done("x.grp.abelian.invariant-factors.07")

# --- x.grp.abelian.invariant-factors.08 (the instance in the solution; not marked script) -----
assert chain_from_list([2, 2, 3, 3, 5, 5]) == (30, 30)
done("x.grp.abelian.invariant-factors.08", "instance only")

# --- x.grp.abelian.invariant-factors.09 (C_m x C_n, instances) --------------------------------
for m in range(1, 13):
    for n in range(1, 13):
        if m * n <= 96:
            assert isomorphic((gcd(m, n), lcm(m, n)), cyc(m, n))
assert_iso((12, 18), (6, 36))
done("x.grp.abelian.invariant-factors.09", "instances m, n <= 12 with mn <= 96")

# --- x.grp.abelian.invariant-factors.11 (exactly four groups) ---------------------------------
assert min(n for n in range(1, 10000) if N(n) == 4) == 36
assert all(P(a) != 4 for a in range(0, 60))
assert all(P(a + 1) >= P(a) for a in range(0, 60))
assert [a for a in range(0, 60) if P(a) == 2] == [2] and [a for a in range(0, 60) if P(a) == 1] == [0, 1]
assert sorted(ch(36)) == sorted([(36,), (2, 18), (3, 12), (6, 6)])
for n in range(1, 5000):  # N(n) = 4 exactly for n = p^2 q^2 m, m squarefree and prime to pq
    es = sorted(factorint(n).values())
    assert (N(n) == 4) == (es.count(2) == 2 and all(e <= 2 for e in es))
for lst, inv in [((4, 9), (36,)), ((2, 2, 9), (2, 18)), ((4, 3, 3), (3, 12)), ((2, 2, 3, 3), (6, 6))]:
    assert_iso(lst, inv)
done("x.grp.abelian.invariant-factors.11")

# --- x.grp.abelian.invariant-factors.12 (order 2m, m odd) -------------------------------------
for m in range(1, 200, 2):
    assert N(2 * m) == N(m)
    new = sorted(chain_from_list(prime_power_list(c) + [2]) for c in ch(m))
    assert new == sorted(ch(2 * m))
    for c in ch(m):
        assert chain_from_list(prime_power_list(c) + [2]) == ((c[:-1] + (2 * c[-1],)) if c else (2,))
assert N(90) == N(45) == 2 and sorted(ch(90)) == [(3, 30), (90,)]
done("x.grp.abelian.invariant-factors.12", "m odd, m < 200")

# --- x.grp.abelian.invariant-factors.13 (true or false) ---------------------------------------
for p, q in [(2, 3), (3, 2), (2, 5), (5, 2), (3, 5), (3, 7)]:
    n = p * p * q
    assert sorted(ch(n)) == sorted([(n,), (p, p * q)])
    assert cyc(p, p * q).exponent() == p * q < n
by_len = Counter(len(c) for c in ch(1000))
assert by_len == Counter({1: 1, 2: 3, 3: 5}) and N(1000) == 9
assert all(len(ch(p ** 4)) == 5 for p in [2, 3, 5, 7])
for c in ch(360):
    g_has_4 = c[-1] % 4 == 0  # an element of order 4 exists iff 4 divides the exponent
    if not g_has_4:
        assert len(c) >= 3
assert all((cyc(*c).order_stats()[4] > 0) == (c[-1] % 4 == 0) for c in ch(360))
done("x.grp.abelian.invariant-factors.13")

# --- x.grp.abelian.invariant-factors.14 (subgroups and quotients) ------------------------------


def chain_of_group(g):
    """Invariant factors of a finite abelian group from its counts |G[p^k]| (part 3 and lesson 06)."""
    n = len(g.elems)
    lst = []
    for p, a in factorint(n).items():
        prev = 1
        counts = []
        for k in range(1, a + 1):
            cur = g.killed(p ** k)
            counts.append(round(log(cur // prev, p)))
            prev = cur
        # counts[k-1] = number of elementary divisors divisible by p^k
        for k in range(1, a + 1):
            here = counts[k - 1] - (counts[k] if k < a else 0)
            lst += [p ** k] * here
    return chain_from_list(lst)


def subgroup_chains(c):
    """The invariant factors of every subgroup of C_c (all are generated by len(c) elements)."""
    g = cyc(*c)
    subs = set()
    for x in g.elems:
        for y in g.elems:
            subs.add(frozenset(g.generated([x, y])))
    out = set()
    for s in subs:
        h = Group(list(s), g.op, g.zero)
        out.add(chain_of_group(h))
    return out


for c in [(4, 8), (2, 12), (6, 6), (2, 8)]:
    for e in subgroup_chains(c):
        s, r = len(e), len(c)
        assert s <= r and all(c[r - j] % e[s - j] == 0 for j in range(1, s + 1))
assert cyc(2, 8).killed(4) == 8 < 16 == cyc(4, 4).killed(4)
assert (4, 4) not in subgroup_chains((2, 8))
G = cyc(6, 36)
H = G.generated([(2, 0), (0, 2)])
assert isomorphic((3, 18), Group(list(H), G.op, G.zero))
done("x.grp.abelian.invariant-factors.14", "part (b); part (a) on all subgroups of four groups")

# --- x.grp.abelian.invariant-factors.15 (the bound) --------------------------------------------
for a in range(1, 40):
    assert P(a) <= 2 ** (a - 1) and (P(a) == 2 ** (a - 1)) == (a <= 2)
for n in range(1, 3000):
    f = factorint(n)
    bound = 2 ** (sum(f.values()) - len(f))
    assert N(n) <= bound and (N(n) == bound) == all(e <= 2 for e in f.values())
assert N(72) == 6 < 8 and N(36) == 4 == 2 ** (4 - 2)
done("x.grp.abelian.invariant-factors.15", "inequality and equality case for n < 3000")

# --- x.grp.abelian.invariant-factors.16 (explore) ----------------------------------------------
vals = [N(n) for n in range(1, 33)]
assert vals == [1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1, 5, 1, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 1, 1, 1, 7]
assert [n for n in range(1, 33) if N(n) == 1 and len(factorint(n)) >= 2] == [6, 10, 14, 15, 21, 22, 26, 30]
assert [n for n in range(1, 33) if N(n) == 2] == [4, 9, 12, 18, 20, 25, 28]
assert [n for n in range(1, 33) if N(n) == 3] == [8, 24, 27]
assert [n for n in range(1, 33) if N(n) == 5] == [16] and [n for n in range(1, 33) if N(n) == 7] == [32]
dist = Counter(N(n) for n in range(1, 101))
assert sorted(dist.items()) == [(1, 61), (2, 22), (3, 7), (4, 2), (5, 4), (6, 1), (7, 2), (11, 1)]
assert max(range(1, 101), key=N) == 64 and N(64) == 11
assert [n for n in range(1, 101) if N(n) == 6] == [72]
assert [n for n in range(1, 101) if N(n) in (4, 6)] == [36, 72, 100]
assert [n for n in range(1, 101) if N(n) == 3] == [8, 24, 27, 40, 54, 56, 88]
for n in range(1, 101):
    f = factorint(n)
    big = [e for e in f.values() if e >= 2]
    assert (N(n) == 2) == (big == [2]) and (N(n) == 3) == (big == [3])
assert sum(N(n) for n in range(1, 101)) == 185
pn = [P(a) for a in range(0, 8)]
assert sorted(set(x for x in pn if x <= 15)) == [1, 2, 3, 5, 7, 11, 15]
assert all(P(a) != 13 for a in range(0, 80))
least = {}
for n in range(1, 2000):
    least.setdefault(N(n), n)
assert [least[k] for k in range(1, 9)] == [1, 4, 8, 36, 16, 72, 32, 900]
assert 13 not in least
done("x.grp.abelian.invariant-factors.16")

# --- x.grp.abelian.invariant-factors.17 (groups needing exactly k generators) -------------------


def P_le(a, k):
    return sum(1 for q in sym_partitions(a) if sum(q.values()) <= k) if a > 0 else 1


def formula(n, k):
    es = list(factorint(n).values())
    return prod(P_le(a, k) for a in es) - prod(P_le(a, k - 1) for a in es)


for n in range(1, 400):
    cnt = Counter(len(c) for c in ch(n))
    for k in range(1, 9):
        assert formula(n, k) == cnt.get(k, 0), (n, k)
assert [P_le(3, k) for k in (1, 2, 3)] == [1, 2, 3] and [P_le(2, k) for k in (1, 2, 3)] == [1, 2, 2]
assert [formula(1000, k) for k in (1, 2, 3)] == [1, 3, 5]
assert [formula(72, k) for k in (1, 2, 3)] == [1, 3, 2]
assert Counter(dg for *_, dg, _, _ in table72) == Counter({1: 1, 2: 3, 3: 2})
done("x.grp.abelian.invariant-factors.17", "formula for n < 400 against a direct count")
