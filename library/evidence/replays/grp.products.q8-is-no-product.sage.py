"""Exhaustive subgroup checks for grp.products.q8-is-no-product."""
from itertools import combinations, product

from sage.all import DihedralGroup, QuadraticField, matrix
from sage.version import version

print(f"Sage {version}")


def frozen(m):
    m.set_immutable()
    return m


def multiply(H, K):
    return {frozen(h * k) if hasattr(h, "set_immutable") else h * k for h in H for k in K}


def subgroups(G, one):
    # A finite subset containing one and closed under products contains inverses.
    return [H for n in range(len(G))
            for rest in combinations(G - {one}, n)
            if multiply(H := {one, *rest}, H) <= H]


def check(name, groups, G, one):
    proper = [H for H in groups if H != G]
    disjoint = commuting = failures = 0
    for H, K in product(proper, repeat=2):
        HK = multiply(H, K)
        if H & K == {one}:
            disjoint += 1
            if name == "Q8":
                assert H == {one} or K == {one}
                assert HK != G
            failures += (HK == G)
        if all(h * k == k * h for h in H for k in K):
            commuting += 1
            assert HK != G
    assert (failures > 0) == (name == "D4")
    print(f"{name} part 1: {disjoint}/{len(proper)**2} pairs meet trivially, "
          f"{failures} of these cover the group")
    print(f"{name} part 2: {commuting}/{len(proper)**2} pairs commute, none cover")


F = QuadraticField(-1, "i")
i = F.gen()
A = matrix(F, [[i, 0], [0, -i]])
B = matrix(F, [[0, 1], [-1, 0]])
C = A * B
I = A.parent().one()
elements = list(map(frozen, [I, -I, A, -A, B, -B, C, -C]))
Q = set(elements)
assert len(Q) == 8 and multiply(Q, Q) == Q
groups = subgroups(Q, I)
names = dict(zip(elements, "I -I A -A B -B C -C".split()))
assert len(groups) == 6 and Q in groups
print("Q8 subgroups:", " ".join(
    "{" + ",".join(names[x] for x in elements if x in H) + "}" for H in groups))
check("Q8", groups, Q, I)
cyclic = [{frozen(x**k) for k in range(4)} for x in (A, B, C)]
for x, H in zip((A, B, C), cyclic):
    assert H in groups and len(H) == 4 and H == {y for y in Q if x*y == y*x}
print("Q8 centralisers of A, B, C equal their cyclic subgroups")
H, K = cyclic[:2]
assert H & K == {I, frozen(-I)} and multiply(H, K) == Q and A*B != B*A
print("Q8 <A><B> = Q8, intersection {I,-I}, AB != BA")

D = DihedralGroup(4)
G = set(D)
assert len(G) == 8
groups = subgroups(G, D.one())
assert len(groups) == 10 and G in groups
check("D4", groups, G, D.one())
