"""Exhaust the seven rows for grp.products.semidirect-products-of-order-12."""

from sage.all import libgap as gap
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version')}")
# Left multiplication on the twelve symbols a^i b^j, indexed by 1+i+6j.
# b a^i = a^(-i) b and b^2 = a^3.
a = gap.PermList([1 + (i + 1) % 6 + 6*j for j in range(2) for i in range(6)])
b = gap.PermList([1 + (3*j - i) % 6 + 6*(1-j) for j in range(2) for i in range(6)])
assert a.Order() == 6 and b**2 == a**3 and b*a*b**-1 == a**-1
targets = {
    "C12": gap.CyclicGroup(12),
    "C6 x C2": gap.AbelianGroup([6, 2]),
    "D6": gap.DihedralGroup(12),
    "Dic3": gap.Group([a, b]),
    "A4": gap.AlternatingGroup(4),
}
ids = {name: tuple(g.IdGroup().sage()) for name, g in targets.items()}
assert len(set(ids.values())) == 5
orders = [[int(x.Order()) for x in g.Elements()] for g in targets.values()]
assert [row.count(2) for row in orders] == [1, 3, 7, 1, 3]
assert 4 in orders[3] and 12 not in orders[3]
assert orders[1].count(6) == 6 and 6 not in orders[4]

models = {"C3": gap.CyclicGroup(3), "C4": gap.CyclicGroup(4),
          "V4": gap.AbelianGroup([2, 2])}
for n, h, count, direct, twisted in [
    ("C3", "C4", 2, "C12", "Dic3"),
    ("C3", "V4", 4, "C6 x C2", "D6"),
    ("C4", "C3", 1, "C12", None),
    ("V4", "C3", 3, "C6 x C2", "A4"),
]:
    N, H = models[n], models[h]
    aut = gap.AutomorphismGroup(N)
    if n == "V4":
        assert aut.IdGroup() == gap.SymmetricGroup(3).IdGroup()
    else:
        assert aut.Size() == 2
    actions = list(gap.AllHomomorphisms(H, aut))
    assert len(actions) == count
    assert all(f != g for i, f in enumerate(actions) for g in actions[:i])
    kernels = []
    nontrivial = 0
    for f in actions:
        active = f.Image().Size() != 1
        if active:
            nontrivial += 1
            if h == "V4":
                K = f.Kernel()
                assert K.Size() == 2 and K not in kernels
                kernels.append(K)
            elif h == "C4":
                y = H.GeneratorsOfGroup()[0]
                assert y.Order() == 4
                assert all(gap.Image(gap.Image(f, y), x) == x**-1 for x in N.Elements())
            else:
                assert gap.Image(f, H.GeneratorsOfGroup()[0]).Order() == 3
        product = gap.SemidirectProduct(H, f, N)
        assert tuple(product.IdGroup().sage()) == ids[twisted if active else direct]
    assert nontrivial == count - 1
    if h == "V4":
        assert len(kernels) == 3
    print(f"{n} by {h}: trivial -> {direct} {ids[direct]}")
    if twisted:
        print(f"{n} by {h}: {nontrivial} nontrivial -> {twisted} {ids[twisted]}")
