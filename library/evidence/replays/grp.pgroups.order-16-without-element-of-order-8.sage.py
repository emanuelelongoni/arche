"""Replay the eight reductions on every eligible (G,A,t) in GAP's order-16 library."""
from itertools import product
from collections import Counter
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


by4 = model((4, 4), lambda i,j,k,l: ((i+(-1)**j*k) % 4, (j+l) % 4))
shear = model((4, 2, 2), lambda i,j,k,r,s,t: ((i+r) % 4, (j+s+k*r) % 2, k ^ t))
dihedral, quaternion = [
    model((2, 4, 2), lambda u,i,j,v,k,l: (u ^ v, (i+(-1)**j*k+z*j*l) % 4, j ^ l))
    for z in (0, 2)]
central = model((4, 2, 2), lambda i,j,k,r,s,t: ((i+r+2*k*s) % 4, j ^ s, k ^ t))
expected = {"E.1": dihedral, "E.e2": shear, "I.1": dihedral, "I.a2": quaternion,
            "I.b": by4, "II.1": central, "III.1": shear, "III.b": by4}


def reduce_case(A, t):
    e = A.One()
    X = list(A.Elements())
    s = t**2

    def tau(x):
        return t*x*t**-1

    images = [tau(x) for x in X]
    assert s in X and all(x in images for x in X)
    assert any(tau(x) != x for x in X) and tau(s) == s
    for x in X:
        assert tau(tau(x)) == x
        v = t*x
        assert v not in X and v**2 == s*tau(x)*x
        for y in X:
            assert tau(x*y) == tau(x)*tau(y) and v*y*v**-1 == tau(y)

    if all(x**2 == e for x in X):
        d = next(x for x in X if tau(x) != x)
        c = d*tau(d)
        V = [e, c, d, c*d]
        assert len(gap.Set(V)) == 4 and tau(c) == c and tau(d) == c*d
        y = next(x for x in X if x not in V)
        b = y if tau(y) == y else y*tau(y) if y*tau(y) != c else y*d
        assert b not in V and tau(b) == b and s in [e, c, b, c*b]
        if s == c:
            t = t*d
        elif s == c*b:
            b = c*b
        assert t**2 in [e, b] and b not in V and tau(b) == b
        return "E.1" if t**2 == e else "E.e2"

    a = next(x for x in X if x.Order() == 4)
    b = next(x for x in X if x.Order() == 2 and x != a**2)
    assert len(gap.Set([a**i*b**j for i in range(4) for j in range(2)])) == 8
    assert tau(a) in [a, a**-1, a*b, a**-1*b] and tau(b) in [b, a**2*b]
    if tau(a) == a**-1 and tau(b) == a**2*b:
        a = a*b
    elif tau(a) == a**-1*b and tau(b) == b:
        b = a**2*b
    assert a.Order() == 4 and b.Order() == 2 and b != a**2
    if tau(a) == a**-1 and tau(b) == b:
        assert all(tau(x) == x**-1 for x in X)
        if s == a**2*b:
            b = s
        assert s in [e, a**2, b]
        return "I.1" if s == e else "I.a2" if s == a**2 else "I.b"
    if tau(a) == a and tau(b) == a**2*b:
        assert s in [e, a**2]
        if s == a**2:
            t = t*b
        assert t**2 == e
        return "II.1"
    assert tau(a) == a*b and tau(b) == b and s in [e, a**2, b, a**2*b]
    if s in [a**2, a**2*b]:
        t = t*a
    assert t**2 in [e, b]
    return "III.1" if t**2 == e else "III.b"


groups = [gap.SmallGroup(16, i+1) for i in range(int(gap.NumberSmallGroups(16)))]
selected = [G for G in groups if not G.IsAbelian() and all(x.Order() != 8 for x in G.Elements())]
assert len(selected) == 5 and set(map(identifier, selected)) == set(expected.values())
seen = set()
for G in selected:
    subgroups = [A for A in G.AllSubgroups() if A.Size() == 8 and A.IsAbelian()]
    counts = Counter()
    for A in subgroups:
        assert G.IsNormal(A)
        for t in G.Elements():
            if t not in list(A.Elements()):
                case = reduce_case(A, t)
                assert expected[case] == identifier(G)
                counts[case] += 1
                seen.add(case)
    assert subgroups and sum(counts.values()) == 8*len(subgroups)
    print(f"IdGroup={identifier(G)} subgroups={len(subgroups)} cases={sorted(counts.items())}")
assert seen == set(expected)

# Present A, its conjugation action and t^2, independently of the library groups.
for case, target in expected.items():
    action, square = case.split(".")
    F = gap.FreeGroup(4 if action == "E" else 3)
    letters = list(F.GeneratorsOfGroup())
    basis, t = letters[:-1], letters[-1]
    a, b = basis[:2]
    rels = [x*y*x**-1*y**-1 for x in basis for y in basis if x != y]
    if action == "E":
        d = basis[2]
        rels += [x**2 for x in basis]
        images = [a, b, a*d]
    else:
        rels += [a**4, b**2]
        images = {"I": [a**-1, b], "II": [a, a**2*b], "III": [a*b, b]}[action]
    rels += [t*x*t**-1*y**-1 for x,y in zip(basis, images)]
    rels.append(t**2 * {"1": F.One(), "e2": b, "a2": a**2, "b": b}[square]**-1)
    P = F / gap(rels)
    assert identifier(P) == target
    print(f"presentation {case}: order 16 IdGroup={target}")
