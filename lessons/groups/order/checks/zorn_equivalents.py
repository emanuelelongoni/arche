"""Checks of the concrete claims in 08-zorn-equivalents.md.

Run from anywhere: python3 lessons/groups/order/checks/zorn_equivalents.py
Plain Python; no third-party packages.

Zorn's lemma, the axiom of choice and their equivalents are statements about all sets,
and no script can check them. What is asserted here is finite: the witnesses that are
finite (C_2, the subgroups of C_2, a two-element antichain, a three-element poset), the
computations of the exercises with definite answers, and the finite shadows of general
statements (the tower of the fixed-point theorem, the one-step extension of a partial
order, the monotone variant, right-invariant orders on small groups), which are checked
by brute force on every poset or group of a small size. A finite shadow is an instance,
not a proof; the lesson says which units are marked `script` and why.
"""
from fractions import Fraction
from itertools import permutations, product, combinations
from math import gcd


def done(unit):
    print("ok", unit)


# --- posets on small labelled sets ------------------------------------------------

def all_posets(n):
    """Every partial order on range(n), as a frozenset of pairs (x, y) meaning x <= y."""
    elts = range(n)
    off = [(x, y) for x in elts for y in elts if x < y]
    found = []
    # each unordered pair {x, y}: incomparable, x < y, or y < x
    for choice in product(range(3), repeat=len(off)):
        rel = {(x, x) for x in elts}
        for (x, y), c in zip(off, choice):
            if c == 1:
                rel.add((x, y))
            elif c == 2:
                rel.add((y, x))
        if all((x, z) in rel for (x, y) in rel for (y2, z) in rel if y == y2):
            found.append(frozenset(rel))
    return found


def leq_of(rel):
    return lambda x, y: (x, y) in rel


def is_chain(S, leq):
    return len(S) > 0 and all(leq(x, y) or leq(y, x) for x in S for y in S)


def subsets(elts):
    elts = list(elts)
    for r in range(len(elts) + 1):
        for c in combinations(elts, r):
            yield frozenset(c)


def sup(S, elts, leq):
    """The supremum of S in the poset, or None."""
    ub = [u for u in elts if all(leq(s, u) for s in S)]
    least = [u for u in ub if all(leq(u, v) for v in ub)]
    return least[0] if least else None


def tower(a, f, elts, leq):
    """The least subset containing a, closed under f and under suprema of chains."""
    T = {a}
    while True:
        new = set(T) | {f[x] for x in T}
        for S in subsets(T):
            if is_chain(S, leq):
                s = sup(S, elts, leq)
                assert s is not None
                new.add(s)
        if new == T:
            return T
        T = new


# grp.order.bourbaki-witt (finite shadow): on every poset with at most 4 points, every
# inflationary map has a fixed point above every a; the tower M from a is a chain, every
# element of M is extreme in the sense of the proof, Lemma 1 holds, and sup M is fixed.
count_maps = 0
POSETS = {n: all_posets(n) for n in range(1, 6)}
assert [len(POSETS[n]) for n in range(1, 6)] == [1, 3, 19, 219, 4231]
for n in range(1, 6):
    for rel in POSETS[n]:
        leq = leq_of(rel)
        elts = list(range(n))
        ups = [[y for y in elts if leq(x, y)] for x in elts]
        for f in product(*ups):  # exactly the inflationary maps
            count_maps += 1
            for a in elts:
                M = tower(a, f, elts, leq)
                assert is_chain(M, leq)
                assert all(leq(a, x) for x in M)
                # every c in M is extreme: x in M, x < c implies f(x) <= c
                for c in M:
                    assert all(leq(f[x], c) for x in M if leq(x, c) and x != c)
                    # Lemma 1: x <= c or f(c) <= x
                    assert all(leq(x, c) or leq(f[c], x) for x in M)
                m = sup(M, elts, leq)
                assert m in M and f[m] == m and leq(a, m)
assert count_maps > 0
done("grp.order.bourbaki-witt (towers on all posets with at most 5 points)")
done("grp.order.bourbaki-witt.proof-the-least-tower-is-a-chain (Lemmas 1 and 2 on the same posets)")


# grp.order.false-fixed-point-monotone-suffices: the two-element antichain with the swap.
anti = frozenset({(0, 0), (1, 1)})
leq = leq_of(anti)
swap = (1, 0)
assert all(sup({x}, [0, 1], leq) == x for x in (0, 1))          # every chain has a sup
assert all(leq(swap[x], swap[y]) for x in (0, 1) for y in (0, 1) if leq(x, y))  # order-preserving
assert all(swap[x] != x for x in (0, 1))                       # no fixed point
assert not leq(0, swap[0])                                     # not inflationary
done("grp.order.false-fixed-point-monotone-suffices")

# x.grp.order.zorn-equivalents.17 (finite shadow): an order-preserving f with a <= f(a)
# has a fixed point above a, on every poset with at most 4 points.
for n in range(1, 5):
    for rel in all_posets(n):
        leq = leq_of(rel)
        elts = list(range(n))
        for f in product(elts, repeat=n):
            if not all(leq(f[x], f[y]) for x in elts for y in elts if leq(x, y)):
                continue
            for a in elts:
                if leq(a, f[a]):
                    assert any(f[m] == m and leq(a, m) for m in elts)
done("x.grp.order.zorn-equivalents.17 (instances: posets with at most 4 points)")


# --- the pair -----------------------------------------------------------------------
# Cosets of 3Z in Z: the least non-negative elements 0, 1, 2 form a transversal.
window = range(-30, 31)
for x in window:
    reps = [t for t in (0, 1, 2) if (x - t) % 3 == 0]
    assert len(reps) == 1
assert [min(y for y in range(0, 100) if (y - r) % 3 == 0) for r in (0, 1, 2)] == [0, 1, 2]
done("grp.order.pair-residues-and-vitali (Case 1, on a window)")


# --- choice and right inverses -----------------------------------------------------

def least_residue(c, n):
    return c % n


# grp.order.eg-least-residues: s(c) = least non-negative element; pi(s(c)) = c, and the
# rule fails to be additive at ([n-1], [1]).
for n in range(2, 13):
    for c in range(n):
        assert least_residue(c, n) % n == c
    assert least_residue(n - 1, n) + least_residue(1, n) == n
    assert least_residue((n - 1 + 1) % n, n) == 0
done("grp.order.eg-least-residues")

# x.grp.order.zorn-equivalents.03
n = 6
fail = [(a, b) for a in range(n) for b in range(n) if (a + b) % n != a + b]
assert len(fail) == 15 == n * (n - 1) // 2
measure = {(a, b): a + b - (a + b) % n for a in range(n) for b in range(n)}
assert set(measure.values()) == {0, n}
for m in range(2, 9):
    f = [(a, b) for a in range(m) for b in range(m) if a + b >= m]
    assert len(f) == m * (m - 1) // 2
# (b) right inverses with values in [0, 2n): two choices per class, so 2^n of them; none
# is additive; (c) no right inverse with values in [-2n, 2n] is additive (instance of: a
# homomorphism Z/n -> Z is zero).
for m in range(2, 7):
    count = 0
    for s in product(*[[c, c + m] for c in range(m)]):
        count += 1
        assert any(s[(a + b) % m] != s[a] + s[b] for a in range(m) for b in range(m))
    assert count == 2 ** m
    for s in product(*[[c + k * m for k in range(-2, 2)] for c in range(m)]):
        assert any(s[(a + b) % m] != s[a] + s[b] for a in range(m) for b in range(m))
assert 2 ** 6 == 64
done("x.grp.order.zorn-equivalents.03")


# --- transport of a group structure -------------------------------------------------

def phi(m):
    """N -> Z: 0, 1, -1, 2, -2, ..."""
    return 0 if m == 0 else ((m + 1) // 2 if m % 2 == 1 else -(m // 2))


def psi(k):
    return 0 if k == 0 else (2 * k - 1 if k > 0 else -2 * k)


assert [phi(m) for m in range(7)] == [0, 1, -1, 2, -2, 3, -3]
assert all(psi(phi(m)) == m for m in range(500)) and all(phi(psi(k)) == k for k in range(-250, 250))


def star(m, n):
    return psi(phi(m) + phi(n))


assert star(3, 4) == 0 and star(1, 1) == 3 and star(5, 2) == 3 and star(2, 2) == 4
assert all(star(0, m) == m == star(m, 0) for m in range(100))
assert star(6, 5) == 0 and star(5, 6) == 0
R = range(40)
assert all(star(star(a, b), c) == star(a, star(b, c)) for a in R for b in R for c in R)
done("x.grp.order.zorn-equivalents.02")

# grp.order.eg-group-structures-by-transport: the bijection from R with one extra point
# to R moves 0, 1, 2, ... one step up and the extra point to 0; checked on N plus the point.
STAR = "extra"


def beta(t):
    return 0 if t == STAR else (t + 1 if isinstance(t, int) and t >= 0 else t)


images = [beta(t) for t in [STAR] + list(range(50))]
assert images == list(range(51))
assert beta(Fraction(1, 2)) == Fraction(1, 2) and beta(-3) == -3
done("grp.order.eg-group-structures-by-transport (on N with the extra point)")

# Finite subsets under symmetric difference: on a three-element set, a group of order 8
# in which every element is its own inverse.
X = [0, 1, 2]
F = list(subsets(X))
assert len(F) == 8
assert all((A ^ B) ^ C == A ^ (B ^ C) for A in F for B in F for C in F)
assert all(A ^ frozenset() == A and A ^ A == frozenset() for A in F)
assert all((A ^ B) in F for A in F for B in F)
done("grp.order.every-set-a-group.proof-finite-subsets-under-symmetric-difference (X with 3 points)")

# grp.order.every-set-a-group.proof-multiply-into-a-well-ordered-part, finite shadow: in
# Z/7 with X = {0, 1, 2} and W = {3, 4, 5, 6} (W does not inject into X), each x has a
# least w in W with x + w in W, and x -> (w, x + w) is injective.
Xs, Ws = [0, 1, 2], [3, 4, 5, 6]
code = {}
for x in Xs:
    w = min(w for w in Ws if (x + w) % 7 in Ws)
    code[x] = (w, (x + w) % 7)
    assert (code[x][1] - code[x][0]) % 7 == x
assert len(set(code.values())) == len(Xs)
done("grp.order.every-set-a-group.proof-multiply-into-a-well-ordered-part (finite shadow)")


# --- small groups -------------------------------------------------------------------

def perm_group(gens, n):
    e = tuple(range(n))
    G = {e}
    frontier = [e]
    while frontier:
        g = frontier.pop()
        for h in gens:
            k = tuple(g[h[i]] for i in range(n))
            if k not in G:
                G.add(k)
                frontier.append(k)
    return sorted(G)


def mul(a, b):  # (ab)(i) = a(b(i))
    return tuple(a[b[i]] for i in range(len(a)))


def cyclic(n):
    return perm_group([tuple((i + 1) % n for i in range(n))], n)


C2, C3, C4 = cyclic(2), cyclic(3), cyclic(4)
V4 = perm_group([(1, 0, 3, 2), (2, 3, 0, 1)], 4)
S3 = perm_group([(1, 0, 2), (1, 2, 0)], 3)
assert (len(C2), len(C3), len(C4), len(V4), len(S3)) == (2, 3, 4, 4, 6)


def right_invariant_total_orders(G):
    """Count total orders (as listings) with a < b implying ac < bc."""
    count = 0
    for listing in permutations(G):
        pos = {g: i for i, g in enumerate(listing)}
        if all(pos[mul(a, c)] < pos[mul(b, c)]
               for a in G for b in G for c in G if pos[a] < pos[b]):
            count += 1
    return count


# grp.order.false-translation-invariant-well-order: C_2 has none (both listings fail).
e, a = C2
assert mul(a, a) == e
for listing in ([e, a], [a, e]):
    pos = {g: i for i, g in enumerate(listing)}
    bad = [(x, y, c) for x in C2 for y in C2 for c in C2
           if pos[x] < pos[y] and not pos[mul(x, c)] < pos[mul(y, c)]]
    assert bad
assert right_invariant_total_orders(C2) == 0
done("grp.order.false-translation-invariant-well-order")

# x.grp.order.zorn-equivalents.18 (instances): no non-trivial finite group of order <= 6
# among those built has a right-invariant total order.
for G in (C2, C3, C4, V4, S3):
    assert right_invariant_total_orders(G) == 0
done("x.grp.order.zorn-equivalents.18 (instances: C_2, C_3, C_4, V_4, S_3)")


def subgroups(G):
    """All subgroups of a finite permutation group, by brute force over subsets."""
    e = G[0]
    out = []
    for r in range(1, len(G) + 1):
        for S in combinations(G, r):
            S = set(S)
            if e in S and all(mul(x, y) in S for x in S for y in S):
                out.append(frozenset(S))
    return out


def generated(S, G):
    e = tuple(range(len(G[0])))
    H = {e} | set(S)
    while True:
        new = H | {mul(x, y) for x in H for y in H}
        if new == H:
            return frozenset(H)
        H = new


# grp.order.false-chain-unions-give-finite-character: the subgroups of C_2, as subsets.
subs = subgroups(C2)
assert set(subs) == {frozenset({e}), frozenset({e, a})}
# closed under unions of non-empty chains: the chains are {e}, {e, a} and both; the
# unions are members
for r in (1, 2):
    for K in combinations(subs, r):
        U = frozenset().union(*K)
        assert U in subs
assert frozenset({e, a}) in subs and frozenset({a}) not in subs
done("grp.order.false-chain-unions-give-finite-character")

# grp.order.eg-finite-character-families (finite shadow, in S_3): the sets of pairwise
# commuting elements and the sets S with x not in <S> are closed under subsets, and
# whether S is pairwise commuting is decided by its subsets of size at most 2.
x = (1, 2, 0)  # a 3-cycle
for S in subsets(S3):
    comm = all(mul(p, q) == mul(q, p) for p in S for q in S)
    assert comm == all(mul(p, q) == mul(q, p) for p, q in combinations(S, 2))
    if comm:
        assert all(all(mul(p, q) == mul(q, p) for p in T for q in T) for T in subsets(S))
    if x not in generated(S, S3):
        assert all(x not in generated(T, S3) for T in subsets(S))
# and the subgroups of S_3 are not closed under subsets
assert any(T not in subgroups(S3) for H in subgroups(S3) for T in subsets(H) if len(T) > 0)
done("grp.order.eg-finite-character-families (finite shadow in S_3)")

# x.grp.order.zorn-equivalents.13 (instances): in S_3 and D_4 (finite, so finitely
# generated), for every proper subgroup H, the maximal members of the family of subsets
# S with <H u S> proper are exactly the maximal subgroups containing H.
D4 = perm_group([(1, 2, 3, 0), (0, 3, 2, 1)], 4)
assert len(D4) == 8
for G in (S3, D4):
    Gset = frozenset(G)
    subsG = subgroups(G)
    maximal_subgroups = [M for M in subsG if M != Gset
                         and not any(M < K < Gset for K in subsG)]
    for H in subsG:
        if H == Gset:
            continue
        fam = [S for S in subsets(G) if generated(H | S, G) != Gset]
        assert all(T in fam for S in fam for T in subsets(S))  # closed under subsets
        maxfam = [S for S in fam if not any(S < T for T in fam)]
        assert sorted(maxfam, key=sorted) == sorted([M for M in maximal_subgroups if H <= M], key=sorted)
done("x.grp.order.zorn-equivalents.13 (instances: S_3, D_4)")


# --- find-flaw on the union of all chains -------------------------------------------
# x.grp.order.zorn-equivalents.10: the poset bot < p, bot < q with p, q incomparable.
V = frozenset({("b", "b"), ("p", "p"), ("q", "q"), ("b", "p"), ("b", "q")})
leq = leq_of(V)
pts = ["b", "p", "q"]
chains_with_bot = [S for S in subsets(pts) if "b" in S and is_chain(S, leq)]
assert sorted(map(sorted, chains_with_bot)) == [["b"], ["b", "p"], ["b", "q"]]
U = frozenset().union(*chains_with_bot)
assert U == frozenset(pts) and not is_chain(U, leq)
maximal_chains = [S for S in chains_with_bot if not any(S < T for T in chains_with_bot)]
assert sorted(map(sorted, maximal_chains)) == [["b", "p"], ["b", "q"]]
done("x.grp.order.zorn-equivalents.10")


# --- well-orderings -----------------------------------------------------------------

# x.grp.order.zorn-equivalents.05: a well-ordering of Q by (|p| + q, p), p/q in lowest
# terms with q >= 1. Each level is finite and the key is injective; the first 19 terms.
def key(r):
    r = Fraction(r)
    return (abs(r.numerator) + r.denominator, r.numerator)


levels = {}
for q in range(1, 40):
    for p in range(-40, 41):
        if gcd(p, q) == 1 and abs(p) + q <= 30:
            levels.setdefault(abs(p) + q, []).append(Fraction(p, q))
assert levels[1] == [Fraction(0)]
allr = [r for h in sorted(levels) for r in levels[h]]
assert len(set(map(key, allr))) == len(allr)
listing = sorted(allr, key=key)
F_ = Fraction
assert listing[:19] == [F_(0), F_(-1), F_(1), F_(-2), F_(-1, 2), F_(1, 2), F_(2), F_(-3),
                        F_(-1, 3), F_(1, 3), F_(3), F_(-4), F_(-3, 2), F_(-2, 3), F_(-1, 4),
                        F_(1, 4), F_(2, 3), F_(3, 2), F_(4)]
assert all(len(levels[h]) == 2 * sum(1 for q in range(1, h) if gcd(h - q, q) == 1)
           for h in range(2, 31))
done("x.grp.order.zorn-equivalents.05 (levels up to 30)")

# Z x Z by (|a| + |b|, a, b): levels finite (4h of them at level h >= 1)
lv = {}
for A in range(-20, 21):
    for B in range(-20, 21):
        h = abs(A) + abs(B)
        if h <= 20:
            lv.setdefault(h, []).append((A, B))
assert len(lv[0]) == 1 and all(len(lv[h]) == 4 * h for h in range(1, 21))
done("x.grp.order.zorn-equivalents.05 (Z x Z, levels up to 20)")

# grp.order.eg-well-orderings: the listing 0, 1, -1, 2, -2, ... of Z is a bijection with
# N on a window, and lexicographic N x N on a window has the expected first terms.
assert sorted(phi(m) for m in range(201)) == list(range(-100, 101))
lexN = sorted(product(range(4), range(4)))
assert lexN[:5] == [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)]
done("grp.order.eg-well-orderings (windows)")


# x.grp.order.zorn-equivalents.06 (instances): on a chain with at most 7 elements every
# order-preserving injection f satisfies f(x) >= x, and the only automorphism is the
# identity; the translation of Z moves 0 to 1 and back by -1.
for k in range(1, 8):
    for f in permutations(range(k)):
        if all(f[i] < f[j] for i in range(k) for j in range(i + 1, k)):
            assert list(f) == list(range(k))
    for f in product(range(k), repeat=k):
        if all(f[i] < f[j] for i in range(k) for j in range(i + 1, k)):
            assert all(f[i] >= i for i in range(k))
done("x.grp.order.zorn-equivalents.06 (instances: chains with at most 7 elements)")

# grp.order.false-union-of-well-orders: A_n = {-n, ..., 0}; A_n is not an initial
# segment of A_{n+1}, and the new element -n-1 lies below every element of A_n.
for n in range(30):
    A_n = set(range(-n, 1))
    A_next = set(range(-n - 1, 1))
    assert A_n < A_next
    assert all(-n - 1 < x for x in A_n)
    assert min(A_next) == -n - 1 < min(A_n)
done("grp.order.false-union-of-well-orders (first 30 terms)")


# x.grp.order.zorn-equivalents.14 (finite shadow): for every partial order on at most 4
# points and every incomparable pair (a, b), R' = R u {(x, y): x <= a, b <= y} is a
# partial order containing (a, b); and every partial order lies in a total order.
for n in range(1, 5):
    posets = all_posets(n)
    totals = [P for P in posets if all((x, y) in P or (y, x) in P for x in range(n) for y in range(n))]
    for rel in posets:
        assert any(rel <= T for T in totals)
        for a_ in range(n):
            for b_ in range(n):
                if (a_, b_) in rel or (b_, a_) in rel:
                    continue
                R2 = set(rel) | {(x_, y_) for x_ in range(n) for y_ in range(n)
                                 if (x_, a_) in rel and (b_, y_) in rel}
                assert frozenset(R2) in posets and (a_, b_) in R2
done("x.grp.order.zorn-equivalents.14 (instances: at most 4 points)")


# x.grp.order.zorn-equivalents.09: the witness on [0, 1].
xs = [Fraction(1, 2) - Fraction(1, k + 3) for k in range(200)]
assert all(xs[k] < xs[k + 1] for k in range(199))
assert all(t < Fraction(1, 2) for t in xs)
assert Fraction(1, 2) < 1
done("x.grp.order.zorn-equivalents.09 (first 200 terms)")


# x.grp.order.zorn-equivalents.16 (finite shadows): (b) the lexicographic product of two
# finite chains is a chain in which every subset has a least element; (d) the
# two-element antichain: every chain has a supremum and there is no greatest element.
for p_ in range(1, 5):
    for q_ in range(1, 5):
        L = sorted(product(range(p_), range(q_)))
        for S in subsets(L):
            if S:
                assert min(S) in S and all(min(S) <= s for s in S)
leq = leq_of(anti)
assert all(sup({x}, [0, 1], leq) == x for x in (0, 1))
assert not any(all(leq(y, g) for y in (0, 1)) for g in (0, 1))
done("x.grp.order.zorn-equivalents.16 (finite shadows)")

# x.grp.order.zorn-equivalents.07: the lines B, E, G, D, A, F, I and what each uses (C and
# H do not belong). Exactly one order of the seven lines respects the dependencies.
uses7 = {"B": set(), "E": {"B"}, "G": {"E"}, "D": {"G"}, "A": {"D", "G"},
         "F": {"A", "G"}, "I": {"F", "A"}}
valid7 = ["".join(o) for o in permutations(uses7)
          if all(o.index(u) < o.index(l) for l in o for u in uses7[l])]
assert valid7 == ["BEGDAFI"]
done("x.grp.order.zorn-equivalents.07")


# x.grp.order.zorn-equivalents.20 (a), the warning (instance): in Z^2 with H = 0, avoiding
# e1 = (1, 0) along a list starting (1, 2), (2, 0) reaches K = {(a, b) : 2a + b = 0 mod 4},
# which avoids e1, and every subgroup strictly above it contains e1, but K lies strictly
# inside the proper subgroup {(a, b) : b even}. Checked on a box of integer points.
box = [(a_, b_) for a_ in range(-12, 13) for b_ in range(-12, 13)]
span = {(i * 1 + j * 2, i * 2 + j * 0) for i in range(-30, 31) for j in range(-30, 31)}
K_box = {v for v in box if (2 * v[0] + v[1]) % 4 == 0}
assert K_box == {v for v in box if v in span}            # <(1,2), (2,0)> = K on the box
assert (1, 0) not in K_box
# subgroups strictly above K correspond to non-zero subgroups of Z/4, all containing 2,
# the image of e1
assert (2 * 1 + 0) % 4 == 2 and all(2 in {(k * g) % 4 for k in range(4)} for g in (1, 2, 3))
assert K_box < {v for v in box if v[1] % 2 == 0} and (0, 1) not in {v for v in box if v[1] % 2 == 0}
done("x.grp.order.zorn-equivalents.20 (instance: the warning in (a))")

# grp.order.eg-finite-character-families, non-example: the empty set is a finite subset of
# every subgroup of S_3 and is not a subgroup.
assert all(frozenset() <= H for H in subgroups(S3)) and frozenset() not in subgroups(S3)
done("grp.order.eg-finite-character-families (non-example: the empty set)")

print("all checks passed")
