"""Compare the three classes in grp.pgroups.order-16-list with GAP's catalogue."""
from itertools import product
from sage.all import libgap as gap, SymmetricGroup
from sage.version import version

print("Sage", version)


def identifier(group):
    assert group.Size() == 16
    return tuple(map(int, group.IdGroup()))


def model(dims, rule):
    elements = list(product(*map(range, dims)))
    sym = SymmetricGroup(16)
    regular = sym.subgroup([sym([1 + elements.index(rule(*x, *y)) for x in elements])
                            for y in elements])
    return identifier(gap(regular))


abelian = {"x".join(f"C{n}" for n in factors): identifier(gap.AbelianGroup(factors))
           for factors in ([16], [8, 2], [4, 4], [4, 2, 2], [2, 2, 2, 2])}
with_eight = {}
for name, rho, sigma in [("D8", -1, 0), ("Q16", -1, 4), ("SD16", 3, 0), ("M16", 5, 0)]:
    with_eight[name] = model((8, 2), lambda i,j,k,l:
                             ((i + (rho*k + sigma*l if j else k)) % 8, j ^ l))

without_eight = {
    "C4_by_C4": model((4, 4), lambda i,j,k,l: ((i+(-1)**j*k) % 4, (j+l) % 4)),
    "C4xC2_by_C2": model((4, 2, 2), lambda i,j,k,r,s,t: ((i+r) % 4, (j+s+k*r) % 2, k ^ t)),
    "C4_central_D4": model((4, 2, 2), lambda i,j,k,r,s,t: ((i+r+2*k*s) % 4, j ^ s, k ^ t)),
}
for name, twist in [("C2xD4", 0), ("C2xQ8", 2)]:
    without_eight[name] = model((2, 4, 2), lambda u,i,j,v,k,l:
                                (u ^ v, (i+(-1)**j*k+twist*j*l) % 4, j ^ l))

# GAP supplies completeness of the catalogue, not a proof of the theorem.
count = int(gap.NumberSmallGroups(16))
assert count == 14
catalogue = [[], [], []]
for index in range(1, count+1):
    G = gap.SmallGroup(16, index)
    category = 0 if G.IsAbelian() else 1 if any(x.Order() == 8 for x in G.Elements()) else 2
    catalogue[category].append(identifier(G))

assert list(map(len, catalogue)) == [5, 4, 5]
assert len(set(abelian.values()) | set(with_eight.values()) | set(without_eight.values())) == 14
for label, models, actual in zip(("abelian", "nonabelian with 8", "nonabelian without 8"),
                                 (abelian, with_eight, without_eight), catalogue):
    assert set(models.values()) == set(actual)
    for name, pair in models.items():
        print(f"{label}: {name} IdGroup={pair}")
