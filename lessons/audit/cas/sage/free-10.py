"""Cross-check Tietze examples with GAP and exact linear algebra in SageMath."""

from itertools import product

from sage.all import FreeGroup, GF, ZZ, libgap, matrix


for n, order in [(3, 8), (4, 5), (5, 11)]:
    free = FreeGroup(n, "x")
    generators = free.gens()
    fibonacci = free / [
        generators[i] * generators[(i+1) % n] * generators[(i+2) % n]**-1
        for i in range(n)
    ]
    assert fibonacci.order() == order
    if n > 3:
        assert fibonacci.abelian_invariants() == (order,)

free = FreeGroup("a,b")
a, b = free.gens()
braid = a*b*a*b**-1*a**-1*b**-1
for n in range(1, 8):
    assert (free / [braid, a**n*b**(-n-1)]).order() == 1

exponents = matrix(ZZ, [[2, 2, 0], [0, 3, 3], [6, 0, -6]])
assert [p**exponents.change_ring(GF(p)).right_nullity() for p in (2, 3, 5, 7)] == [
    4, 9, 5, 7
]

d4 = libgap.DihedralGroup(8)
q8 = libgap.QuaternionGroup(8)
targets = [libgap.CyclicGroup(2), libgap.CyclicGroup(3), libgap.SymmetricGroup(3), d4]
for target, expected_d4, expected_q8 in zip(targets, [4, 1, 10, 36], [4, 1, 10, 28]):
    identity = target.One()
    pairs = list(product(target.Elements(), repeat=2))
    assert sum(x**4 == y**2 == y*x*y*x == identity for x, y in pairs) == expected_d4
    assert sum(
        x**4 == identity and x**2 == y**2 and y*x*y.Inverse()*x == identity
        for x, y in pairs
    ) == expected_q8

s3 = targets[2]
braid_solutions = [(x, y) for x, y in product(s3.Elements(), repeat=2) if x*y*x == y*x*y]
assert len(braid_solutions) == 12
assert sum(libgap.Group(x, y).Size() == 6 for x, y in braid_solutions) == 6

print("Finite Tietze examples, exponent-sum ranks and homomorphism counts verified.")
