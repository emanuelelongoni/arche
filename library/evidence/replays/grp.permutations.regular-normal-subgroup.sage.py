"""Finite replay of grp.permutations.regular-normal-subgroup and its examples."""

from itertools import permutations
from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap


# GAP acts on the right, so a^h = h^-1 * a * h applies h last.
scan = gap.eval("""function(G,n)
    local N,H,A,h,a,t,count;
    t := Transitivity(G,[1..n]);
    H := Stabilizer(G,1);
    count := 0;
    for N in NormalSubgroups(G) do
        if IsRegular(N,[1..n]) then
            count := count + 1;
            A := Elements(N);
            if Length(A) <> n or Set(A,a -> 1^a) <> [1..n] then return fail; fi;
            for h in H do
                for a in A do
                    if not (a^h in N) or 1^(a^h) <> (1^a)^h then return fail; fi;
                od;
            od;
            if t >= 2 and Set(Orbit(H,First(A,a -> a <> ()),OnPoints))
                <> Difference(A,[()]) then return fail; fi;
            if t >= 3 and n <> 3 and not ForAll(A,a -> a^2 = ()) then return fail; fi;
            if t >= 4 and n <> 4 then return fail; fi;
        fi;
    od;
    return [count,t];
end""")


def census(n):
    if n <= 7:
        groups = [c.Representative() for c in gap.SymmetricGroup(n).ConjugacyClassesSubgroups()
                  if gap.IsTransitive(c.Representative(), list(range(1, n + 1)))]
    else:
        groups = [gap.TransitiveGroup(n, i + 1) for i in range(int(gap.NrTransitiveGroups(n)))]
    assert len(groups) == {3: 2, 4: 5, 5: 5, 6: 16, 7: 7, 8: 50, 9: 34}[n]
    totals = [0] * 4
    for G in groups:
        result = scan(G, n)
        assert result != gap.fail, (n, G)
        count, t = map(int, result)
        assert 1 <= t <= n
        for i in range(min(t, 4)):
            totals[i] += count
    print(f"n={n}: {len(groups)} groups, pairs (all, 2-, 3-, 4-transitive) = {totals}")


# Independently use image tuples in the prose convention, with the base
# point first in X. The list N is in the claimed order of the labels.
def example(name, X, G, N, H, degree):
    def mul(a, b):
        return tuple(a[X.index(i)] for i in b)

    def conj(h, a):
        return mul(mul(h, a), tuple(X[h.index(i)] for i in X))

    assert X in N and set(N) <= G and len(N) == len(X)
    assert all(mul(a, b) in G for a in G for b in G)
    assert all(mul(a, b) in N for a in N for b in N)
    assert all(conj(g, a) in N for g in G for a in N)
    assert [a[0] for a in N] == list(X)
    assert all(sorted(a[i] for a in N) == list(X) for i in range(len(X)))
    assert {g for g in G if g[0] == X[0]} == H
    assert all(conj(h, a)[0] == h[X.index(a[0])] for h in H for a in N)
    for k in range(1, 5):
        targets = set(permutations(X, k))
        assert (bool(targets) and {g[:k] for g in G} == targets) == (k <= degree)
    if degree >= 2:
        assert {conj(h, N[1]) for h in H} == set(N[1:])

    if name == "A3 in S3":
        assert len(G) == 2 * len(N) and all(mul(a, a) != X for a in N[1:])
        assert conj((1, 3, 2), N[1]) == N[2]
    elif name.startswith("V"):
        assert [conj((1, 3, 4, 2), a) for a in N[1:]] == N[2:] + N[1:2]
        assert all(mul(a, b) == c for a, b, c in permutations(N[1:]))
        assert all(mul(a, a) == X for a in N)
        if name == "V in S4":
            assert {tuple(conj(h, a) for a in N[1:]) for h in H} == set(permutations(N[1:]))
    elif name == "translations":
        assert len(G) == 20 and len(list(permutations(X, 3))) == 60
        for a in X[1:]:
            for c in X:
                h = phi(a, c)
                assert mul(h, tuple(pow(a, -1, 5) * (i-c) % 5 for i in X)) == X
                for b in X:
                    assert conj(h, N[b]) == N[a*b % 5]
        assert mul(N[1], N[1]) == N[2] != X
    else:
        r, s = N[1], (1, 4, 3, 2)
        assert len(G) == 8 and G == set(N) | {mul(s, a) for a in N}
        assert [mul(r, a) for a in N] == N[1:] + N[:1]
        assert mul(N[2], N[2]) == X != N[2]
        assert [conj(s, a) for a in N[1:]] == N[:0:-1]
        assert all(conj(g, r) != N[2] for g in G)
    print(f"{name}: x={X[0]}, |G|={len(G)}, |N|={len(N)}, |G_x|={len(H)}, maximal k={degree}")


def phi(a, b):
    return tuple((a*i+b) % 5 for i in range(5))


print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
for n in range(3, 8):
    census(n)
if gap.LoadPackage("transgrp"):
    census(8)
    census(9)
for n in (5, 6, 7):
    assert not any(gap.IsRegular(N, list(range(1, n+1)))
                   for N in gap.SymmetricGroup(n).NormalSubgroups())
    print(f"S{n}: no regular normal subgroup")

T = (1, 2, 3)
example("A3 in S3", T, set(permutations(T)), [T, (2, 3, 1), (3, 1, 2)], {T, (1, 3, 2)}, 3)
Q = (1, 2, 3, 4)
V = [Q, (2, 1, 4, 3), (3, 4, 1, 2), (4, 3, 2, 1)]
S = set(permutations(Q))
A = {g for g in S if sum(a > b for i, a in enumerate(g) for b in g[i+1:]) % 2 == 0}
example("V in A4", Q, A, V, {Q, (1, 3, 4, 2), (1, 4, 2, 3)}, 2)
example("V in S4", Q, S, V, {(1,) + p for p in permutations(Q[1:])}, 4)
Z = tuple(range(5))
example("translations", Z, {phi(a, b) for a in Z[1:] for b in Z},
        [phi(1, b) for b in Z], {phi(a, 0) for a in Z[1:]}, 2)
R = [Q[i:] + Q[:i] for i in range(4)]
example("rotations", Q, set(R) | {a[::-1] for a in R}, R, {Q, (1, 4, 3, 2)}, 1)
