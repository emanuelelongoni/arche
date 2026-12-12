"""Finite replay of the primitive group theorem, proof steps and boundaries."""

from itertools import combinations
from math import factorial

from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap


def cycle(points):
    return gap.eval("(" + ",".join(map(str, points)) + ")")


def check_relation(group, points, cycles):
    classes = {i: {i} for i in points}
    for c in cycles:
        support = {int(i) for i in c.MovedPoints()}
        for i in support:
            classes[i].update(support)
    for i in points:
        assert i in classes[i]
        for j in classes[i]:
            assert i in classes[j] and classes[j] <= classes[i]
        for g in group.GeneratorsOfGroup():
            assert {int(gap.OnPoints(j, g)) for j in classes[i]} == classes[int(gap.OnPoints(i, g))]


def check_degree(n, expected):
    S, A = gap.SymmetricGroup(n), gap.AlternatingGroup(n)
    points = list(range(1, n + 1))
    if n <= 7:
        reps = (c.Representative() for c in S.ConjugacyClassesSubgroups())
    else:
        reps = (gap.TransitiveGroup(n, i) for i in range(1, int(gap.NrTransitiveGroups(n)) + 1))
    candidates = {k: [cycle(t) for t in combinations(points, k)] for k in (2, 3)}
    total = primitive = 0
    hits, prim_hits = [0, 0], [0, 0]
    for K in reps:
        if not K.IsTransitive(points):
            continue
        total += 1
        prim = bool(K.IsPrimitive(points))
        primitive += prim
        for j, k in enumerate((2, 3)):
            # One orientation per support suffices for membership, then include both.
            cycles = [c for c in candidates[k] if c in K]
            if k == 3:
                cycles += [c ** -1 for c in cycles]
            if n <= 7:
                H = K.Subgroup(cycles)
                assert K.IsNormal(H)
                assert bool(H.IsTrivial()) == (not cycles)
                if prim and not H.IsTrivial():
                    assert H.IsTransitive(points)
            if not cycles:
                continue
            hits[j] += 1
            if n <= 7:
                check_relation(K, points, cycles)
            if k == 3 and n in (3, 4, 5, 7):
                assert K.IsSubgroup(A)
            if prim:
                prim_hits[j] += 1
                if k == 2:
                    assert K == S
                else:
                    assert K.IsSubgroup(A) and K in (A, S)
    assert total == expected, (n, total)
    print(f"n={n}: transitive={total}, primitive={primitive}, primitive with (2,3)-cycles={prim_hits}")
    if n <= 7:
        print(f"n={n}: invariant relations (2,3)={hits}, both normal subgroup checks={total}")
        if n in (3, 4, 5, 7):
            print(f"n={n}: all {hits[1]} transitive groups with a 3-cycle contain A_n")


def prime_examples():
    for p in (2, 3, 5, 7, 11):
        c = cycle(range(1, p + 1))
        C = gap.Group([c])
        assert C.Size() == p and C.IsPrimitive()
        if p >= 5:
            assert not C.IsSubgroup(gap.AlternatingGroup(p))
        else:
            assert C == (gap.SymmetricGroup(2) if p == 2 else gap.AlternatingGroup(3))
        print(f"p={p}: primitive cyclic order {p}, " + ("excludes A_p" if p >= 5 else "equals S_2 or A_3"))
    maps = [gap.PermList([(a*i + b) % 5 or 5 for i in range(1, 6)])
            for a in range(1, 5) for b in range(5)]
    F = gap.Group(maps)
    assert len(gap.Set(maps)) == F.Size() == 20
    assert cycle(range(1, 6)) in F and F.IsPrimitive() and not F.IsCyclic()
    assert not F.IsSubgroup(gap.AlternatingGroup(5))
    print("n=5: affine group primitive, noncyclic, order 20, contains translation, excludes A_5")


def partitions():
    for k, m in ((3, 2), (4, 2), (3, 3), (5, 2)):
        n = k * m
        blocks = [list(range(i + 1, i + k + 1)) for i in range(0, n, k)]
        W = gap.SymmetricGroup(n).Stabilizer(blocks, gap.OnSetsSets)
        assert W.Size() == factorial(k)**m * factorial(m)
        assert W.IsTransitive() and not W.IsPrimitive()
        assert cycle((1, 2, 3)) in W and cycle((1, 2, k + 1)) not in W
        assert not W.IsSubgroup(gap.AlternatingGroup(n))
        if n == 6:
            assert W.Size() == 72 and cycle((1, 2)) in W and gap.eval("(1,4)(2,5)(3,6)") in W
        print(f"k={k}, m={m}: order {W.Size()}, transitive imprimitive, internal 3-cycle, excludes crossing cycle and A_{n}")


if __name__ == "__main__":
    print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
    for degree, count in enumerate((1, 2, 5, 5, 16, 7), 2):
        check_degree(degree, count)
    if gap.eval('LoadPackage("transgrp") = true'):
        check_degree(8, 50)
        check_degree(9, 34)
    else:
        print("GAP transgrp unavailable, skipped degrees 8 and 9")
    prime_examples()
    partitions()
