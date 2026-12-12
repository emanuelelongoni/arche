"""Finite checks for Higman's cyclic relations and the open-chain witness."""
from sage.all import ZZ, libgap, matrix
from sage.env import SAGE_VERSION

atoms = [
    "grp.free.higman-relations-no-finite-quotients",
    "grp.free.higman-two-generators-trivial",
    "grp.free.higman-three-generators-trivial",
    "grp.free.false-higman-chain-without-the-closing-relation",
    "grp.free.false-higman-chain-without-the-closing-relation.witness",
]

print("Sage", SAGE_VERSION)
print("GAP", libgap.eval("GAPInfo.Version"))
if not all(bool(libgap.SmallGroupsAvailable(m)) for m in range(1, 61)):
    raise RuntimeError("Small groups library unavailable for some order through 60")

# One row per a, one column per b, in the same enumeration of G.
relation = libgap.eval("""function(G)
    local el, entry;
    entry := function(a, b)
        if a*b*a^-1 = b^2 then return 1; else return 0; fi;
    end;
    el := Elements(G);
    return [List(el, Order),
            List(el, a -> List(el, b -> entry(a,b)))];
end""")
groups = pairs = 0
lengths = range(1, 7)
totals = dict.fromkeys(lengths, 0)
for m in range(1, 61):
    for i in range(1, int(libgap.NumberSmallGroups(m)) + 1):
        orders, rows = relation(libgap.SmallGroup(m, i)).sage()
        assert len(orders) == m and orders.count(1) == 1
        adjacency = matrix(ZZ, rows, sparse=True)
        identity = orders.index(1)
        assert adjacency[identity, identity] == 1
        for u, v in adjacency.nonzero_positions():
            k, t = ZZ(orders[u]), ZZ(orders[v])
            if t != 1:
                assert m >= 6, (m, i, u, v)
                assert t.divides(2**k - 1)
                assert k != 1 and k.prime_divisors()[0] < t.prime_divisors()[0]
                pairs += 1
        # The trace counts closed walks with distinguished starting position.
        walks = adjacency
        for n in lengths:
            count = walks.trace()
            assert count == 1, (m, i, n, count)
            totals[n] += count
            walks = walks * adjacency
        groups += 1

print(f"{groups} groups of orders 1..60, {pairs} related pairs with b != 1")
print("No related pair with b != 1 below order 6")
for n in lengths:
    print(f"n={n}: {totals[n]} closed walks, only the identity tuple in each group")

# The index of the trivial subgroup is the number of columns of a GAP coset table.
presentation_order = libgap.eval("""function(n)
    local F, x, rels, P, table;
    F := FreeGroup(n);
    x := GeneratorsOfGroup(F);
    rels := List([1..n], i -> x[i]*x[i mod n + 1]*x[i]^-1*x[i mod n + 1]^-2);
    P := F / rels;
    table := CosetTable(P, TrivialSubgroup(P));
    return Length(table[1]);
end""")
for n in (2, 3):
    size = int(presentation_order(n))
    assert size == 1
    print(f"Coset enumeration: |H_{n}| = {size}")

S = libgap.SymmetricGroup(3)
e = S.One()
a, b = libgap.eval("(1,2)"), libgap.eval("(1,2,3)")
assert a in S and b in S and a != e and b != e
for n in range(2, 6):
    x = [a, b] + [e] * (n - 2)
    assert all(u*v*u**-1 == v**2 for u, v in zip(x, x[1:]))
    assert x[-1]*a*x[-1]**-1 != a**2
print("S3, n=2..5: first two entries nonidentity, chain holds, closing relation fails")
