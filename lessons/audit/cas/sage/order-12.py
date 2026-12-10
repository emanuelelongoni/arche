"""Independent finite checks for the Archē lesson on modular lattices."""
from collections import Counter
from functools import cached_property, lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm, prod

from sage.all import SetPartitions, ZZ, divisors, libgap as gap
from sage.version import version


class FiniteLattice:
    """Recover meet and join from a finite partial order."""

    def __init__(self, elements, leq):
        self.items = tuple(elements)
        self.index = {x: i for i, x in enumerate(self.items)}
        self.indices = range(len(self.items))
        self.lower = tuple(
            frozenset(i for i, x in enumerate(self.items) if leq(x, y))
            for y in self.items
        )
        self.upper = tuple(frozenset(j for j in self.indices if i in self.lower[j])
                           for i in self.indices)
        self.bottom, = (i for i in self.indices if len(self.lower[i]) == 1)
        self.top, = (i for i in self.indices if len(self.upper[i]) == 1)
        self.meet = tuple(tuple(self._extremum(self.lower[i] & self.lower[j], self.lower)
                                for j in self.indices) for i in self.indices)
        self.join = tuple(tuple(self._extremum(self.upper[i] & self.upper[j], self.upper)
                                for j in self.indices) for i in self.indices)

    @staticmethod
    def _extremum(bounds, candidates):
        extreme, = (i for i in bounds if bounds <= candidates[i])
        return extreme

    def modular_values(self, x, y, z):
        x, y, z = (self.index[v] for v in (x, y, z))
        assert x in self.lower[z]
        return tuple(self.items[i] for i in (self.join[x][self.meet[y][z]],
                                              self.meet[self.join[x][y]][z]))

    @cached_property
    def modular(self):
        return all(self.join[x][self.meet[y][z]] == self.meet[self.join[x][y]][z]
                   for z in self.indices for x in self.lower[z] for y in self.indices)

    @cached_property
    def distributive(self):
        return all(self.meet[x][self.join[y][z]] == self.join[self.meet[x][y]][self.meet[x][z]]
                   for x, y, z in product(self.indices, repeat=3))

    @cached_property
    def complements(self):
        return tuple(tuple(y for y in self.indices if self.meet[x][y] == self.bottom
                           and self.join[x][y] == self.top) for x in self.indices)

    @lru_cache(maxsize=None)
    def chain_counts(self, low, high):
        if low == high:
            return Counter({0: 1})
        counts = Counter()
        for h in (self.upper[low] & self.lower[high]) - {low}:
            if len(self.upper[low] & self.lower[h]) == 2:
                for length, count in self.chain_counts(h, high).items():
                    counts[length + 1] += count
        return counts

    def check_theorems(self):
        if self.modular:
            assert all(len(self.chain_counts(i, j)) == 1
                       for i in self.indices for j in self.upper[i])
        meet, join = self.meet, self.join
        for x, y, z in product(self.indices, repeat=3):
            lower_median = join[join[meet[x][y]][meet[y][z]]][meet[z][x]]
            upper_median = meet[meet[join[x][y]][join[y][z]]][join[z][x]]
            if self.distributive:
                assert lower_median == upper_median
            if (self.modular and meet[x][join[y][z]] != join[meet[x][y]][meet[x][z]]):
                inner = [join[meet[t][upper_median]][lower_median] for t in (x, y, z)]
                assert len(set(inner + [lower_median, upper_median])) == 5
                assert all(meet[i][j] == lower_median and join[i][j] == upper_median
                           for i, j in combinations(inner, 2))
            if x in self.lower[z] and join[x][meet[y][z]] != meet[join[x][y]][z]:
                low, high = meet[y][z], join[x][y]
                u, v = join[x][low], meet[high][z]
                assert len({low, u, v, y, high}) == 5
                assert low in self.lower[u] and u in self.lower[v] and v in self.lower[high]
                assert all(meet[i][y] == low and join[i][y] == high for i in (u, v))
        if self.modular:
            for a, b in product(self.indices, repeat=2):
                first = self.upper[meet[a][b]] & self.lower[a]
                second = self.upper[b] & self.lower[join[a][b]]
                assert {join[x][b] for x in first} == second
                assert all(meet[join[x][b]][a] == x for x in first)
                assert all(join[meet[y][a]][b] == y for y in second)
                ca = self.chain_counts(self.bottom, a)
                cb = self.chain_counts(self.bottom, b)
                cm = self.chain_counts(self.bottom, meet[a][b])
                cj = self.chain_counts(self.bottom, join[a][b])
                assert next(iter(ca)) + next(iter(cb)) == next(iter(cm)) + next(iter(cj))


def members(group):
    return frozenset(group.Elements())


def subgroup_lattice(group, normal=False):
    subgroups = group.NormalSubgroups() if normal else group.AllSubgroups()
    return FiniteLattice([members(h) for h in subgroups], lambda x, y: x <= y)


def product_set(a, b):
    return frozenset(x * y for x, y in product(a, b))


def powerset_lattice(n):
    items = [frozenset(c) for k in range(n + 1) for c in combinations(range(n), k)]
    return FiniteLattice(items, lambda a, b: a <= b)


def divisor_lattice(n):
    return FiniteLattice(divisors(n), lambda a, b: b % a == 0)


def partition_lattice(n):
    def as_relation(partition):
        return frozenset((i, j) for b in partition for i in b for j in b)

    lattice = FiniteLattice([as_relation(p) for p in SetPartitions(n)], lambda a, b: a <= b)
    return lattice, as_relation


def height_two(n):
    return FiniteLattice(range(n + 2), lambda a, b: a == b or a == 0 or b == n + 1)


def small_lattices(n):
    """Enumerate topologically ordered posets, then identify isomorphic lattices."""
    pairs = tuple(combinations(range(n), 2))
    orders = set()
    for mask in range(1 << len(pairs)):
        edges = frozenset(pair for i, pair in enumerate(pairs) if mask & (1 << i))
        if any((i, k) not in edges for i, j in edges for j2, k in edges if j == j2):
            continue
        try:
            lattice = FiniteLattice(range(n), lambda a, b: a == b or (a, b) in edges)
        except ValueError:
            continue
        canonical = min(tuple(sorted((perm[i], perm[j]) for i, j in edges))
                        for perm in permutations(range(n)))
        if canonical not in orders:
            orders.add(canonical)
            yield lattice


def group_from_cycles(*cycles):
    return gap.Group([gap.eval(c) for c in cycles])


def D(n):
    return gap.DihedralGroup(2 * n)


print(f"SageMath {version}; GAP {gap.eval('GAPInfo.Version')}")
q8 = gap.QuaternionGroup(8)
i, j, minus_one = q8.GeneratorsOfGroup()
assert int(i.Order()) == int(j.Order()) == 4 and i**2 == j**2 == minus_one
q8_lattice = subgroup_lattice(q8)
assert len(q8_lattice.items) == len(q8.NormalSubgroups()) == 6 and q8_lattice.modular
zq8, iq8, jq8, kq8 = map(lambda x: members(gap.Group([x])), (minus_one, i, j, i*j))
assert q8_lattice.modular_values(zq8, jq8, iq8) == (zq8, zq8)
assert q8_lattice.modular_values(iq8, jq8, members(q8)) == (members(q8), members(q8))
assert q8_lattice.modular_values(zq8, iq8, jq8) == (zq8, zq8)
assert all(x & y == zq8 and product_set(x, y) == members(q8)
           for x, y in combinations((iq8, jq8, kq8), 2))

r, s = map(gap.eval, ("(1,2,3,4)", "(2,4)"))
d4 = gap.Group([r, s])
H, K, L = [members(gap.Group(x)) for x in ([s], [s*r], [s, r**2])]
d4_lattice = subgroup_lattice(d4)
assert d4_lattice.modular_values(H, K, L) == (H, L)
identity = d4.Identity()
# GAP permutation products apply the left factor first; the lesson uses the opposite convention.
assert product_set(K, H) == {identity, s, s*r, r**3}
assert product_set(H, K) == {identity, s, s*r, r}
assert product_set(K, H) & L == H and r**2 not in product_set(K, H)
zd4, rd4, k2d4 = [members(gap.Group(x)) for x in ([r**2], [r], [r**2, s*r])]
d4_normal = subgroup_lattice(d4, normal=True)
assert len(d4_normal.items) == 6 and d4_normal.modular and not d4_normal.distributive
assert all(x & y == zd4 and product_set(x, y) == members(d4)
           for x, y in combinations((rd4, L, k2d4), 2))
assert sorted(map(len, q8_lattice.items)) == [1, 2, 4, 4, 4, 8]

s3 = gap.SymmetricGroup(3)
a4 = gap.AlternatingGroup(4)
s4 = gap.SymmetricGroup(4)
v4 = group_from_cycles("(1,2)(3,4)", "(1,3)(2,4)")
v = members(v4)
a4_lattice = subgroup_lattice(a4)
a4_double = members(group_from_cycles("(1,2)(3,4)"))
a4_triple = members(group_from_cycles("(1,2,3)"))
assert a4_lattice.modular_values(a4_double, a4_triple, v) == (a4_double, v)
assert not any(len(h) == 6 for h in a4_lattice.items)
s4_lattice = subgroup_lattice(s4)
h = subgroup_lattice(s3)
assert sorted(map(len, (x for x in s4_lattice.items if v <= x))) == [4, 8, 8, 8, 12, 24]
assert {product_set(k, v) for k in h.items} == {x for x in s4_lattice.items if v <= x}
assert all(product_set(k, v) & members(s3) == k for k in h.items)
assert all(len(k1) * len(product_set(k0, v)) == len(k0) * len(product_set(k1, v))
           for k0, k1 in product(h.items, repeat=2) if k0 <= k1)

s3_t = tuple(members(group_from_cycles(c)) for c in ("(1,2)", "(1,3)", "(2,3)"))
s3_h, s3_k, s3_l = s3_t
assert len(product_set(s3_h, s3_k)) == 4 and product_set(s3_h, s3_k) != product_set(s3_k, s3_h)
assert product_set(s3_h, s3_k) != product_set(s3_h, s3_l)
s3_lattice = subgroup_lattice(s3)
assert s3_lattice.modular and not s3_lattice.distributive
assert len(s3_lattice.items) == 6
hi, ki, li = (s3_lattice.index[t] for t in s3_t)
assert s3_lattice.join[hi][ki] == s3_lattice.join[hi][li] == s3_lattice.top
assert s3_lattice.meet[hi][ki] == s3_lattice.meet[hi][li] == s3_lattice.bottom

d6 = group_from_cycles("(1,2)", "(1,3)", "(4,5)")
h6, k6, l6 = map(members, (group_from_cycles("(1,2)"), group_from_cycles("(1,3)(4,5)"),
                           group_from_cycles("(1,2)", "(4,5)")))
assert subgroup_lattice(d6).modular_values(h6, k6, l6) == (h6, l6)
x, y = map(gap.eval, ("(1,2)", "(1,3)(4,5)"))
assert (y*x)**3 == gap.eval("(4,5)")

# A strict counterexample to the claim that permuting is necessary, away from L = G.
k6_plain = members(group_from_cycles("(1,3)"))
assert h6 < l6 < members(d6) and not k6_plain <= l6
assert product_set(h6, k6_plain) != product_set(k6_plain, h6)
assert subgroup_lattice(d6).modular_values(h6, k6_plain, l6) == (h6, h6)

dic3 = gap.SmallGroup(12, 1)
assert int(dic3.Size()) == 12
a, b = next((a, b) for a, b in product(dic3.Elements(), repeat=2)
            if int(a.Order()) == 6 and int(b.Order()) == 4
            and b*a*b**-1 == a**-1 and b**2 == a**3)
dic3_lattice = subgroup_lattice(dic3)
dic3_expected = [gap.Group([x]) for x in (dic3.Identity(), a**3, a**2, a, b, a*b, a**2*b)]
assert set(dic3_lattice.items) == {members(h) for h in dic3_expected + [dic3]}
assert dic3_lattice.modular and not dic3_lattice.distributive
assert len(product_set(members(gap.Group([b])), members(gap.Group([a*b])))) == 8

groups = [(n, g) for n in range(1, 13) for g in gap.AllSmallGroups(n)]
assert len(groups) == 24
nonmodular = set()
for n, group in groups:
    l = subgroup_lattice(group)
    l.check_theorems()
    normal = subgroup_lattice(group, normal=True)
    assert normal.modular
    assert l.distributive == bool(group.IsCyclic())
    if not l.modular:
        nonmodular.add(tuple(map(int, group.IdGroup())))
    for a, b, c in product(l.items, repeat=3):
        if a <= c:
            assert product_set(a, b & c) == product_set(a, b) & c
            if product_set(a, b) == product_set(b, a):
                assert l.modular_values(a, b, c)[0] == l.modular_values(a, b, c)[1]
assert nonmodular == {tuple(map(int, group.IdGroup())) for group in (d4, a4, d6)}
print("group checks: all 24 isomorphism types of orders 1–12; D4, A4 and D6 are nonmodular")

expected = [(s4, True, {3: 1}), (gap.CyclicGroup(60), False, {4: 12}),
            (q8, False, {3: 3}), (a4, False, {2: 4, 3: 3}), (d4, False, {3: 7})]
for group, normal, counts in expected:
    lattice = subgroup_lattice(group, normal)
    result = lattice.chain_counts(lattice.bottom, lattice.top)
    assert result == counts, (group, result)
assert [subgroup_lattice(g, True).distributive for g in (s3, a4, s4, v4, q8, d4)] == [True]*3 + [False]*3
for g in (q8, d4):
    assert [int(x) for x in g.FactorGroup(g.Centre()).IdGroup()] == [4, 2]
assert not subgroup_lattice(s4).modular
c6 = subgroup_lattice(gap.CyclicGroup(6))
assert c6.distributive and any(i not in c6.lower[j] and j not in c6.lower[i]
                               for i, j in combinations(c6.indices, 2))
for g, order, count in ((s3, 2, 3), (gap.AbelianGroup([3, 3]), 3, 4)):
    l = subgroup_lattice(g)
    atoms = [a for a in l.lower[l.top] if len(l.items[a]) == order]
    assert len(atoms) == count and all(l.meet[i][j] == l.bottom and l.join[i][j] == l.top
                                      for i, j in combinations(atoms, 2))

for n in range(3, 13):
    group = D(n)
    subgroup = subgroup_lattice(group)
    assert subgroup.modular == bool(ZZ(n).is_prime())
    assert not subgroup.distributive
    assert subgroup_lattice(group, normal=True).modular
print("dihedral checks: D3–D12, with modularity exactly at prime parameter")

for a, b, results in ((12, 10, [2, 4, 6, 12]), (20, 6, [2, 4, 10, 20])):
    lattice = divisor_lattice(60)
    i, j = lattice.index[a], lattice.index[b]
    low, high = lattice.meet[i][j], lattice.join[i][j]
    lower_interval = sorted(lattice.items[k] for k in lattice.upper[low] & lattice.lower[i])
    upper_interval = sorted(lattice.items[k] for k in lattice.upper[j] & lattice.lower[high])
    assert lower_interval == results
    assert upper_interval == [lcm(int(x), b) for x in results]
    assert results == [gcd(int(y), a) for y in upper_interval]
assert divisor_lattice(30).modular_values(2, 15, 6) == (6, 6)
div12 = divisor_lattice(12)
assert div12.distributive and div12.items[div12.join[div12.index[2]][div12.index[3]]] == 6
for n in range(1, 101):
    assert all(divisor_lattice(n).complements) == bool(ZZ(n).is_squarefree())
bool3 = powerset_lattice(3)
div30 = divisor_lattice(30)

def prime_product(s):
    return prod([2, 3, 5][i] for i in s)
for a, b in product(bool3.indices, repeat=2):
    i, j = (div30.index[prime_product(bool3.items[t])] for t in (a, b))
    assert div30.items[div30.meet[i][j]] == prime_product(bool3.items[bool3.meet[a][b]])
    assert div30.items[div30.join[i][j]] == prime_product(bool3.items[bool3.join[a][b]])
    assert bool3.complements[bool3.meet[a][b]][0] == bool3.join[bool3.complements[a][0]][bool3.complements[b][0]]
    assert bool3.complements[bool3.join[a][b]][0] == bool3.meet[bool3.complements[a][0]][bool3.complements[b][0]]

for n in range(1, 7):
    m = height_two(n)
    assert m.modular and m.distributive == (n <= 2)
    if n == 3:
        assert all(len(m.complements[i]) == 2 for i in range(1, 4))
m3_with_new_top = FiniteLattice(range(6),
                                lambda x, y: x == y or x == 0 or y == 5 or y == 4 and x < 4)
assert not m3_with_new_top.distributive
assert [len(x) for x in m3_with_new_top.complements] == [1, 0, 0, 0, 0, 1]
n5 = FiniteLattice(range(5), lambda x, y: x == y or x == 0 or y == 4 or (x,y) == (1,2))
assert not n5.modular and n5.modular_values(1,3,2) == (1,2)
assert (n5.items[n5.meet[2][3]], n5.items[n5.join[2][3]]) == (0,4)
for n in range(1, 6):
    ls = list(small_lattices(n))
    assert len(ls) == [0, 1, 1, 1, 2, 5][n]
    assert sum(not lattice.modular for lattice in ls) == (n == 5)
    assert sum(not lattice.distributive for lattice in ls) == (2 if n == 5 else 0)
    for lattice in ls:
        lattice.check_theorems()
        atom_join = lattice.bottom
        for i in lattice.indices:
            if len(lattice.lower[i]) == 2:
                atom_join = lattice.join[atom_join][i]
        if lattice.modular and atom_join == lattice.top:
            assert all(lattice.complements)

p3, r3 = partition_lattice(3)
assert len(p3.items) == 5 and p3.modular and not p3.distributive
p4, r4 = partition_lattice(4)
a, b, c = [p4.index[r4(t)] for t in ([[1,2],[3],[4]], [[1,3],[2,4]], [[1,2],[3,4]])]
assert a in p4.lower[c] and p4.meet[a][b] == p4.meet[b][c] == p4.bottom
assert p4.join[a][b] == p4.join[b][c] == p4.top and not p4.modular
for p, g in ((2, gap.AbelianGroup([2, 2, 2])), (3, gap.AbelianGroup([3, 3])),
             (2, gap.AbelianGroup([2, 4]))):
    lattice = subgroup_lattice(g)
    for i, h in enumerate(lattice.items):
        assert p ** next(iter(lattice.chain_counts(lattice.bottom, i))) == len(h)
    if int(g.Exponent()) in (2,3):
        assert all(lattice.complements)
print("lattice checks: small posets, partition lattices, divisor lattices, complements and chain lengths")
print("PASS")
