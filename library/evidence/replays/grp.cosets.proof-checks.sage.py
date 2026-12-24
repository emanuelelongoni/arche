"""Finite case checks for 13 cosets proof atoms. Does not check a general proof."""
from sage.all import libgap, is_prime
from collections import Counter
from itertools import combinations
counts = Counter()

# Index group elements once and use table lookups throughout.
for n in range(1, 25):
    for i in range(1, int(libgap.NumberSmallGroups(n)) + 1):
        gapG = libgap.SmallGroup(n, i)
        E = list(gapG.AsList())
        G = frozenset(range(n))
        e = E.index(gapG.One())
        m = [[E.index(x * y) for y in E] for x in E]
        inv = [row.index(e) for row in m]
        subs = {frozenset((E.index(x) for x in H.AsList())) for H in gapG.AllSubgroups()}


        # Use left translates of subsets, including cosets inside intermediate groups.
        def left(x, H):
            return frozenset((m[x][h] for h in H))


        def cosets(H, U):
            return {left(x, H) for x in U}


        def normal(H):
            return all((left(x, H) == {m[h][x] for h in H} for x in G))


        def powers(x):
            p = [e]
            while m[p[-1]][x] != e:
                p.append(m[p[-1]][x])
            return p

        cyc = {frozenset(powers(x)) for x in G}
        counts['groups'] += 1

        # Refine each G/H block by translates of the H/K blocks.
        for H in subs:
            GH = cosets(H, G)
            for K in subs:
                if K <= H:
                    HK = cosets(K, H)
                    GK = cosets(K, G)
                    refinements = [left(min(A), B) for A in GH for B in HK]
                    assert len(GK) == len(GH) * len(HK) and set(refinements) == GK
                    counts['strict towers'] += int(K < H < G)

                    # Check uniqueness inside H and normality in G independently.
                    if H in cyc and normal(H):
                        assert [U for U in subs if U <= H and len(U) == len(K)] == [K]
                        assert normal(K)
                        counts['cyclic normal inclusions'] += 1

            # The first d powers represent the cosets and repeat with period d.
            if G in cyc:
                for x in G:
                    P = powers(x)
                    if len(P) == n:
                        d = n // len(H)
                        assert frozenset(P[::d]) == H
                        assert [left(y, H) for y in P] == [left(y, H) for y in P[:d]] * len(H)
                        assert {left(y, H) for y in P[:d]} == GH and len(GH) == d
                        counts['cyclic quotients by generator'] += 1

        # The two blocks are the subgroup and its complement.
        halves = {H for H in subs if len(H) * 2 == n}
        for H in halves:
            outside = G - H
            assert normal(H)
            for x in G:
                assert left(x, H) == (H if x in H else outside)
                assert left(x, outside) == (outside if x in H else H)
                assert m[x][x] in H and (x in H) == (inv[x] in H)
                for y in G:
                    assert (m[x][y] in H) == ((x in H) == (y in H))
                    assert m[m[x][y]][m[inv[x]][inv[y]]] in H
            for K in subs:
                if not K <= H:
                    D = K & H
                    assert len(K) == 2 * len(D)
                    assert left(min(K - H), D) == K - H
                    counts['restrictions'] += 1
            counts['index two'] += 1

        # Compare the equal-sign kernel with the actual lattice above D.
        for H, K in combinations(halves, 2):
            D = H & K
            L = D | G - (H | K)
            assert cosets(D, G) == {D, H - K, K - H, G - (H | K)} and n == 4 * len(D)
            assert {U for U in halves if D <= U} == {H, K, L}
            counts['index two pairs'] += 1

        # Compute centralisers by pairwise commutation and compare with GAP class counts.
        C = [frozenset((y for y in G if m[x][y] == m[y][x])) for x in G]
        Z = frozenset((x for x in G if C[x] == G))
        q = n // len(Z)
        assert not is_prime(q)
        if q > 1:
            assert all((frozenset().union(*(left(y, Z) for y in powers(x))) != G for x in G))
            for x in G - Z:
                assert Z < C[x] < G and q == n // len(C[x]) * (len(C[x]) // len(Z))
            pairs = sum(map(len, C))
            k = int(gapG.NrConjugacyClasses())
            assert 8 * pairs == 8 * k * n <= 4 * n * (n + len(Z)) <= 5 * n * n
            assert (8 * pairs == 5 * n * n) == (q == 4)
            counts['nonabelian'] += 1
            counts['equality'] += int(q == 4)

assert counts['groups'] == 74

# Keep a separate finite scope for each proof.
print(
    "grp.cosets.index-multiplicative.proof-refine-the-partition: "
    "Every K <= H <= G, including {strict towers} strict towers, refining G/H by H/K gives exactly G/K with multiplicative index.".format_map(counts)
)
print(
    "grp.cosets.subgroup-of-normal-cyclic.proof-unique-subgroup-of-its-order: "
    "All {cyclic normal inclusions} inclusions K <= H with H cyclic normal, K unique of its order in H and normal in G.".format_map(counts)
)
print(
    "grp.cosets.index-two-normal.proof-action-on-the-two-cosets: "
    "For {index two} index-two subgroups, translation permutes the two blocks according to membership and all left and right cosets agree.".format_map(counts)
)
print(
    "grp.cosets.index-two-parity.proof-only-two-cosets: "
    "All element pairs for {index two} index-two subgroups, product inside iff labels agree and inversion preserves membership.".format_map(counts)
)
print(
    "grp.cosets.index-two-parity.proof-multiply-in-the-quotient: "
    "For {index two} index-two subgroups, every representative translates both cosets according to the C2 table.".format_map(counts)
)
print(
    "grp.cosets.index-two-contains-squares.proof-parity-rule: "
    "Every square and commutator lies inside each of {index two} index-two subgroups, with membership parity checked on all products.".format_map(counts)
)
print(
    "grp.cosets.index-two-contains-squares.proof-quotient-of-order-two: "
    "For {index two} index-two subgroups, both coset actions and all square and commutator images agree with C2.".format_map(counts)
)
print(
    "grp.cosets.index-two-meets-subgroup.proof-restrict-the-parity-map: "
    "All {restrictions} restrictions to subgroups not contained in the index-two subgroup, checking the two fibres as equal-sized cosets.".format_map(counts)
)
print(
    "grp.cosets.two-subgroups-of-index-two.proof-parity-in-each: "
    "All {index two pairs} unordered pairs, the four sign regions are cosets of the intersection and precisely three index-two subgroups contain it.".format_map(counts)
)
print(
    "grp.cosets.quotient-of-cyclic.proof-coset-of-a-generator-generates: "
    "All {cyclic quotients by generator} finite cyclic group, subgroup and generator choices, subgroup exponent step and quotient generator period.".format_map(counts)
)
print(
    "grp.cosets.central-quotient-not-prime.proof-prime-order-is-cyclic: "
    "Centre index never prime, and no single coset generates the central quotient in the {nonabelian} nonabelian groups.".format_map(counts)
)
print(
    "grp.cosets.central-quotient-not-prime.proof-factor-through-a-centraliser: "
    "For every noncentral element of the {nonabelian} nonabelian groups, its centraliser strictly interpolates and factors the centre index.".format_map(counts)
)
print(
    "grp.cosets.commuting-probability.proof-bound-centralisers-and-centre: "
    "All {nonabelian} nonabelian groups, commuting pair count equals group order times class count, both bounds hold and equality occurs precisely at centre index four ({equality} cases).".format_map(counts)
)
