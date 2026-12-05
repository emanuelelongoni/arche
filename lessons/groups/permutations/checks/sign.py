"""Checks of the concrete claims in 05-sign.md.

Run from the cluster directory: python3 checks/sign.py
Needs sympy only for the polynomial and determinant checks. Points are numbered from 1, as in the lesson.

Convention, as in the lesson: permutations compose right to left, so the product
s t means "apply t first, then s": (s t)(i) = s(t(i)).
A permutation of {1, ..., n} is stored as a tuple p of length n + 1 with p[0] = 0 and
p[i] the image of i. Lines marked "instances" check general claims for small cases
only; such checks do not earn the mark check=script (see the Check record).
"""
from itertools import combinations, permutations, product
from math import comb, factorial, lcm

from sympy import Matrix, expand, prod as sprod, symbols, sympify


# ---------------------------------------------------------------- helpers
def ident(n):
    return tuple(range(n + 1))


def compose(s, t):
    """The product s t: t first, then s."""
    assert len(s) == len(t)
    return tuple(s[t[i]] for i in range(len(t)))


def mul(n, *ps):
    """p1 p2 ... pk, read right to left: pk is applied first."""
    r = ident(n)
    for p in ps:
        r = compose(r, p)
    return r


def inverse(p):
    q = [0] * len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)


def cyc(n, *cycles):
    """The product of the given disjoint cycles, as a permutation of {1, ..., n}."""
    p = list(range(n + 1))
    seen = set()
    for c in cycles:
        assert not (seen & set(c)), "cycles given to cyc must be disjoint"
        seen |= set(c)
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return tuple(p)


def tr(n, a, b):
    return cyc(n, (a, b))


def adj(n, i):
    return tr(n, i, i + 1)


def from_row(row):
    return (0,) + tuple(row)


def perms(n):
    return [(0,) + p for p in permutations(range(1, n + 1))]


def cycles(p):
    """All cycles of p, fixed points included, each starting at its least point."""
    n = len(p) - 1
    seen, out = set(), []
    for i in range(1, n + 1):
        if i in seen:
            continue
        c, j = [i], p[i]
        seen.add(i)
        while j != i:
            c.append(j)
            seen.add(j)
            j = p[j]
        out.append(tuple(c))
    return out


def ncycles(p):
    return len(cycles(p))


def ctype(p):
    return tuple(sorted((len(c) for c in cycles(p)), reverse=True))


def inv(p):
    n = len(p) - 1
    return sum(1 for i in range(1, n + 1) for j in range(i + 1, n + 1) if p[i] > p[j])


def sgn(p):
    """The sign, computed as (-1)^(n - c); the other formulas are compared with it below."""
    return (-1) ** (len(p) - 1 - ncycles(p))


def order(p):
    return lcm(*[len(c) for c in cycles(p)])


def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def type_sign(t):
    return (-1) ** sum(k - 1 for k in t)


def type_count(t):
    n = sum(t)
    denom = 1
    for k in set(t):
        m = t.count(k)
        denom *= k ** m * factorial(m)
    return factorial(n) // denom


def words(n, length):
    ts = [tr(n, a, b) for a, b in combinations(range(1, n + 1), 2)]
    for w in product(ts, repeat=length):
        yield mul(n, *w)


def done(unit):
    print("ok", unit)


def instances(unit, what):
    print("instances", unit, "-", what)


# ---------------------------------------------------------------- pair
U = "grp.permutations.pair-sign-words-in-s3-and-s4"
# Case 1, S_3
e3 = ident(3)
assert mul(3, tr(3, 1, 2), tr(3, 1, 2)) == e3
assert mul(3, tr(3, 1, 2), tr(3, 1, 3), tr(3, 1, 2), tr(3, 2, 3)) == e3
c123 = cyc(3, (1, 2, 3))
assert mul(3, tr(3, 1, 3), tr(3, 1, 2)) == c123
assert mul(3, tr(3, 1, 2), tr(3, 2, 3)) == c123
assert mul(3, tr(3, 1, 2), tr(3, 1, 3), tr(3, 2, 3), tr(3, 1, 2)) == c123
assert mul(3, tr(3, 1, 3), tr(3, 2, 3), tr(3, 1, 3)) == tr(3, 1, 2)
lengths = {}
for L in range(1, 6):
    for p in words(3, L):
        lengths.setdefault(p, set()).add(L)
assert sum(3 ** L for L in range(1, 6)) == 363
assert lengths[e3] == {2, 4} and lengths[c123] == {2, 4} and lengths[cyc(3, (1, 3, 2))] == {2, 4}
for a, b in combinations(range(1, 4), 2):
    assert lengths[tr(3, a, b)] == {1, 3, 5}
# Case 2, S_4
c1234 = cyc(4, (1, 2, 3, 4))
assert mul(4, tr(4, 1, 4), tr(4, 1, 3), tr(4, 1, 2)) == c1234
assert mul(4, tr(4, 1, 2), tr(4, 1, 3), tr(4, 3, 4), tr(4, 1, 4), tr(4, 2, 4)) == c1234
d = cyc(4, (1, 2), (3, 4))
assert mul(4, tr(4, 1, 2), tr(4, 1, 3), tr(4, 3, 4), tr(4, 1, 4)) == d
lengths4 = {}
for L in range(1, 6):
    for p in words(4, L):
        lengths4.setdefault(p, set()).add(L)
assert sum(6 ** L for L in range(1, 6)) == 9330
assert lengths4[ident(4)] == {2, 4} and lengths4[c1234] == {3, 5} and lengths4[d] == {2, 4}
assert lengths4[tr(4, 1, 2)] == {1, 3, 5}
assert len(lengths4) == 24
for p, Ls in lengths4.items():
    assert len({L % 2 for L in Ls}) == 1                    # one parity per permutation
    assert all(L % 2 == (4 - ncycles(p)) % 2 for L in Ls)   # and it is the parity of n - c
for p, Ls in lengths.items():
    assert all(L % 2 == (3 - ncycles(p)) % 2 for L in Ls)
# the counts of cycles quoted in the answer
assert (ncycles(e3), ncycles(c123), ncycles(tr(3, 1, 2))) == (3, 1, 2)
assert (ncycles(c1234), ncycles(d)) == (1, 2)
done(U)

# ---------------------------------------------------------------- statements
U = "grp.permutations.even-and-odd"
assert mul(4, tr(4, 1, 4), tr(4, 1, 3)) == cyc(4, (1, 3, 4))
done(U)

U = "grp.permutations.sign"
for n in range(1, 7):
    # every permutation is a product of transpositions (n >= 2), and the parity agrees with n - c
    for p in perms(n):
        assert (-1) ** inv(p) == sgn(p)
    if n >= 2:
        assert sgn(tr(n, 1, 2)) == -1
        for p in perms(n):
            for q in perms(n) if n <= 4 else []:
                assert sgn(compose(p, q)) == sgn(p) * sgn(q)
instances(U, "sgn = (-1)^inv = (-1)^(n-c) on S_n for n <= 6; multiplicative on S_n for n <= 4")

# ---------------------------------------------------------------- proofs
U = "grp.permutations.sign.proof-identity-is-not-an-odd-product"
# the three rewriting identities, for all distinct labels in {1, ..., 5}
n = 5
for a, x, u, v in permutations(range(1, n + 1), 4):
    # a factor disjoint from {a, x} commutes past (a x)
    assert mul(n, tr(n, u, v), tr(n, a, x)) == mul(n, tr(n, a, x), tr(n, u, v))
for a, x, u in permutations(range(1, n + 1), 3):
    assert mul(n, tr(n, x, u), tr(n, a, x)) == mul(n, tr(n, a, u), tr(n, u, x))   # case (iii)
    assert mul(n, tr(n, a, u), tr(n, a, x)) == mul(n, tr(n, a, x), tr(n, x, u))   # case (iv)
    assert mul(n, tr(n, a, x), tr(n, a, x)) == ident(n)                           # case (i)
    assert mul(n, tr(n, x, u), tr(n, a, x)) == cyc(n, (a, u, x))
    assert mul(n, tr(n, a, u), tr(n, a, x)) == cyc(n, (a, x, u))
done(U)


def push_left(word):
    """Run the rewriting of the proof on a word (list of pairs) whose product is to be tested.

    Returns ('cancel', shorter word) or ('lonely', word) where the first factor is the only
    one containing its point a. The product is preserved at every step.
    """
    n = 6
    word = [tuple(t) for t in word]
    a = word[0][0]
    before = mul(n, *[tr(n, *t) for t in word])
    while True:
        k = max(i for i, t in enumerate(word) if a in t)
        if k == 0:
            assert mul(n, *[tr(n, *t) for t in word]) == before
            return "lonely", word
        left, right = word[k - 1], word[k]
        x = right[0] if right[1] == a else right[1]
        if set(left) == {a, x}:
            new = word[:k - 1] + word[k + 1:]
            assert mul(n, *[tr(n, *t) for t in new]) == before
            return "cancel", new
        if not (set(left) & {a, x}):
            word[k - 1], word[k] = right, left
        elif x in left:
            u = left[0] if left[1] == x else left[1]
            word[k - 1], word[k] = (a, u), (u, x)
        else:
            u = left[0] if left[1] == a else left[1]
            word[k - 1], word[k] = (a, x), (x, u)
        assert mul(n, *[tr(n, *t) for t in word]) == before
        assert all(a not in t for t in word[k:])


count = 0
pairs6 = list(combinations(range(1, 7), 2))
for L in (3, 5):
    for w in product(pairs6[:9], repeat=L) if L == 5 else product(pairs6, repeat=L):
        result, new = push_left(list(w))
        if result == "lonely":
            p = mul(6, *[tr(6, *t) for t in new])
            a, b = new[0]
            assert p[a] == b != a       # the product moves a, so it is not the identity
        count += 1
assert count == 15 ** 3 + 9 ** 5
instances(U, "the rewriting run on every word of length 3 in S_6 and every word of length 5 in 9 transpositions")

U = "grp.permutations.sign.proof-count-inversions"
for n in range(2, 9):
    for a, b in combinations(range(1, n + 1), 2):
        w = [adj(n, i) for i in range(a, b - 1)] + [adj(n, b - 1)] + [adj(n, i) for i in range(b - 2, a - 1, -1)]
        assert len(w) == 2 * (b - a) - 1
        assert mul(n, *w) == tr(n, a, b)
for n in range(2, 6):
    for p in perms(n):
        for i in range(1, n):
            assert abs(inv(compose(p, adj(n, i))) - inv(p)) == 1
instances(U, "(a b) as 2(b-a)-1 adjacent transpositions for n <= 8; inv(p s_i) = inv(p) +- 1 for n <= 5")

U = "grp.permutations.sign.proof-count-cycles"
for n in range(2, 6):
    for p in perms(n):
        for a, b in combinations(range(1, n + 1), 2):
            assert abs(ncycles(compose(p, tr(n, a, b))) - ncycles(p)) == 1
instances(U, "c(p (a b)) = c(p) +- 1 for n <= 5")

X = symbols("x1:9")


def act(p, f):
    """The substitution x_k -> x_{p(k)}, applied to the variables of f all at once."""
    n = len(p) - 1
    return sympify(f).xreplace({X[k - 1]: X[p[k] - 1] for k in range(1, n + 1)})


def delta(n):
    return sprod([X[j - 1] - X[i - 1] for i in range(1, n + 1) for j in range(i + 1, n + 1)])


U = "grp.permutations.sign.proof-act-on-the-difference-product"
for n in range(1, 5):
    D = delta(n)
    for p in perms(n):
        assert expand(act(p, D) - (-1) ** inv(p) * D) == 0
# the rule is a left action: sigma(tau g) = (sigma tau) g, tested on polynomials that are not symmetric
gs = [X[0] + 2 * X[1] + 3 * X[2], X[0] ** 3 * X[1] ** 2 * X[2] + 5 * X[1]]
for s_ in perms(3):
    for t_ in perms(3):
        for g in gs:
            assert expand(act(s_, act(t_, g)) - act(compose(s_, t_), g)) == 0
instances(U, "sigma Delta = (-1)^inv Delta on S_n, n <= 4; the substitution is a left action on S_3")

# ---------------------------------------------------------------- sign of a cycle, formulas, uniqueness
U = "grp.permutations.sign-of-a-cycle"
for n in range(2, 8):
    for k in range(2, n + 1):
        std = cyc(n, tuple(range(1, k + 1)))
        assert inv(std) == k - 1
        assert from_row(list(range(2, k + 1)) + [1] + list(range(k + 1, n + 1))) == std
        assert sgn(std) == (-1) ** (k - 1)
instances(U, "the row of (1 2 ... k) and its k-1 inversions, n <= 7")

U = "grp.permutations.sign-formulas"
for n in range(1, 7):
    for p in perms(n):
        by_cycles = 1
        for c in cycles(p):
            by_cycles *= (-1) ** (len(c) - 1)
        assert by_cycles == (-1) ** inv(p) == (-1) ** (n - ncycles(p))
instances(U, "the three formulas agree on S_n for n <= 6")

U = "grp.permutations.sign-is-unique"
for n in (2, 3):
    G = perms(n)
    homs = []
    for values in product((1, -1), repeat=len(G)):
        f = dict(zip(G, values))
        if all(f[compose(p, q)] == f[p] * f[q] for p in G for q in G):
            homs.append(f)
    assert len(homs) == 2
    assert any(all(f[p] == sgn(p) for p in G) for f in homs)
instances(U, "exactly two homomorphisms S_n -> {1,-1} for n = 2, 3 by brute force")

U = "grp.permutations.sign-on-a-finite-set"
# X is a set of five labels that are not numbers; every numbering beta of X gives the same sign
Xs = ["p", "q", "r", "s", "t"]
N = len(Xs)


def transport(beta, pi):
    """beta pi beta^-1, as a permutation of {1, ..., N}; beta and pi are dicts."""
    binv = {v: k for k, v in beta.items()}
    return (0,) + tuple(beta[pi[binv[i]]] for i in range(1, N + 1))


def cycles_on(pi):
    seen, c = set(), 0
    for x in pi:
        if x not in seen:
            c += 1
            y = x
            while y not in seen:
                seen.add(y)
                y = pi[y]
    return c


numberings = [dict(zip(Xs, img)) for img in permutations(range(1, N + 1))]
perms_X = [dict(zip(Xs, img)) for img in permutations(Xs)]
sign_X = {}
for pi in perms_X:
    values = {sgn(transport(b, pi)) for b in numberings}
    assert len(values) == 1                                       # part 2: independent of beta
    v = values.pop()
    assert v == (-1) ** (N - cycles_on(pi))                       # part 4
    sign_X[tuple(sorted(pi.items()))] = v
for x_, y_ in combinations(Xs, 2):                                # part 3: transpositions of X are odd
    t = {z: z for z in Xs}
    t[x_], t[y_] = y_, x_
    assert sign_X[tuple(sorted(t.items()))] == -1
for pi in perms_X[::7]:                                           # part 3: multiplicative
    for rho in perms_X[::5]:
        prod_ = {z: pi[rho[z]] for z in Xs}
        assert sign_X[tuple(sorted(prod_.items()))] == sign_X[tuple(sorted(pi.items()))] * sign_X[tuple(sorted(rho.items()))]
instances(U, "a set of 5 labels: all 120 numberings give one sign, equal to (-1)^(N-c); transpositions odd; multiplicative")

# ---------------------------------------------------------------- examples
U = "grp.permutations.eg-sign-s3-by-inversions"
table = {(1, 2, 3): (0, ident(3)), (2, 1, 3): (1, tr(3, 1, 2)), (1, 3, 2): (1, tr(3, 2, 3)),
         (2, 3, 1): (2, cyc(3, (1, 2, 3))), (3, 1, 2): (2, cyc(3, (1, 3, 2))), (3, 2, 1): (3, tr(3, 1, 3))}
for row, (k, p) in table.items():
    assert from_row(row) == p and inv(p) == k
assert sorted(inv(p) for p in perms(3)) == [0, 1, 1, 2, 2, 3]
assert [sgn(p) for p in (ident(3), cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2)))] == [1, 1, 1]
assert {sgn(tr(3, a, b)) for a, b in combinations(range(1, 4), 2)} == {-1}
assert mul(3, adj(3, 1), adj(3, 2), adj(3, 1)) == tr(3, 1, 3)
assert all(mul(3, *w) != tr(3, 1, 3) for L in (0, 1, 2) for w in product([adj(3, 1), adj(3, 2)], repeat=L))
done(U)

U = "grp.permutations.eg-sign-by-cycle-type"
s5 = {(1, 1, 1, 1, 1): (1, 1), (2, 1, 1, 1): (10, -1), (2, 2, 1): (15, 1), (3, 1, 1): (20, 1),
      (3, 2): (20, -1), (4, 1): (30, -1), (5,): (24, 1)}
s6 = {(1,) * 6: (1, 1), (2, 1, 1, 1, 1): (15, -1), (2, 2, 1, 1): (45, 1), (2, 2, 2): (15, -1),
      (3, 1, 1, 1): (40, 1), (3, 2, 1): (120, -1), (3, 3): (40, 1), (4, 1, 1): (90, -1),
      (4, 2): (90, 1), (5, 1): (144, 1), (6,): (120, -1)}
for n, tab in ((5, s5), (6, s6)):
    assert set(tab) == set(partitions(n))
    for t, (cnt, sg) in tab.items():
        assert type_count(t) == cnt and type_sign(t) == sg
    assert sum(c for c, s in tab.values() if s == 1) == factorial(n) // 2
    census = {}
    for p in perms(n):
        census.setdefault(ctype(p), set()).add(sgn(p))
    assert all(census[t] == {tab[t][1]} for t in tab)
done(U)

U = "grp.permutations.eg-sign-difference-product-n3"
x1, x2, x3 = X[0], X[1], X[2]
D3 = (x2 - x1) * (x3 - x1) * (x3 - x2)
assert expand(D3 - delta(3)) == 0
assert act(tr(3, 1, 2), D3) == (x1 - x2) * (x3 - x2) * (x3 - x1)
assert expand(act(tr(3, 1, 2), D3) + D3) == 0
assert act(cyc(3, (1, 2, 3)), D3) == (x3 - x2) * (x1 - x2) * (x1 - x3)
assert expand(act(cyc(3, (1, 2, 3)), D3) - D3) == 0
done(U)

U = "grp.permutations.eg-sign-reversal"
for n in range(1, 14):
    w = from_row(range(n, 0, -1))
    assert inv(w) == n * (n - 1) // 2
    assert n - ncycles(w) == n // 2
    assert (sgn(w) == 1) == (n % 4 in (0, 1))
instances(U, "the reversal of 1..n for n <= 13")

U = "grp.permutations.eg-sign-quarter-turn"
q = cyc(20, (1, 2, 3, 4), (9, 10, 11, 12))     # corners 1..8, edges 9..20
assert sgn(cyc(8, (1, 2, 3, 4))) == -1 and sgn(cyc(12, (1, 2, 3, 4))) == -1 and sgn(q) == 1
assert sgn(tr(20, 1, 2)) == -1
q_inv = inverse(q)                              # the quarter turn the other way
assert sgn(cyc(8, (4, 3, 2, 1))) == -1 and sgn(cyc(12, (4, 3, 2, 1))) == -1 and sgn(q_inv) == 1
half8, half12 = mul(8, cyc(8, (1, 2, 3, 4)), cyc(8, (1, 2, 3, 4))), mul(12, cyc(12, (1, 2, 3, 4)), cyc(12, (1, 2, 3, 4)))
assert sgn(half8) == 1 and sgn(half12) == 1     # a half turn multiplies both signs by +1
done(U)

U = "grp.permutations.eg-sign-permutation-matrices"


def pmatrix(p):
    n = len(p) - 1
    return Matrix(n, n, lambda i, j: 1 if i + 1 == p[j + 1] else 0)   # column j is e_{p(j)}


for p in perms(4):
    assert pmatrix(p).det() == sgn(p)
    for q_ in perms(4)[::5]:
        assert pmatrix(p) * pmatrix(q_) == pmatrix(compose(p, q_))
instances(U, "P_s P_t = P_(st) and det P_s = sgn s on S_4")

# ---------------------------------------------------------------- false statements
U = "grp.permutations.false-even-order-means-odd"
w_ = cyc(4, (1, 2), (3, 4))
assert order(w_) == 2 and sgn(w_) == 1
assert order(cyc(4, (1, 2, 3, 4))) == 4 and sgn(cyc(4, (1, 2, 3, 4))) == -1
assert all((order(p) % 2 == 0) == (sgn(p) == -1) for p in perms(3))
done(U)

U = "grp.permutations.false-even-length-cycle-is-even"
assert sgn(tr(2, 1, 2)) == -1 and sgn(cyc(4, (1, 2, 3, 4))) == -1
done(U)

U = "grp.permutations.false-sign-is-parity-of-cycle-count"
assert ncycles(ident(3)) == 3 and sgn(ident(3)) == 1 and ncycles(ident(1)) == 1
for n in range(1, 7):
    agrees = all((-1) ** ncycles(p) == sgn(p) for p in perms(n))
    assert agrees == (n % 2 == 0)
done(U)

U = "grp.permutations.false-every-even-permutation-is-a-square"


def squares(n):
    return {compose(p, p) for p in perms(n)}


for n in range(1, 6):
    assert all(p in squares(n) for p in perms(n) if sgn(p) == 1)
sq6 = squares(6)
wit = cyc(6, (1, 2, 3, 4), (5, 6))
assert sgn(wit) == 1 and wit not in sq6
for a, b, c_, d_ in permutations(range(1, 5)):
    g4 = cyc(4, (a, c_, b, d_))
    assert compose(g4, g4) == cyc(4, (a, b), (c_, d_))
g3 = cyc(3, (1, 2, 3))
assert compose(inverse(g3), inverse(g3)) == g3
g5 = cyc(5, (1, 2, 3, 4, 5))
g5c = mul(5, g5, g5, g5)
assert compose(g5c, g5c) == g5
assert {ctype(p) for p in perms(6) if sgn(p) == 1 and p not in sq6} == {(4, 2)}
done(U)

U = "grp.permutations.false-parity-for-any-generating-set"
assert mul(3, cyc(3, (1, 3, 2)), cyc(3, (1, 3, 2))) == cyc(3, (1, 2, 3))
assert order(cyc(3, (1, 2, 3))) == 3
assert mul(3, cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))) == ident(3)
assert mul(3, cyc(3, (1, 2, 3)), cyc(3, (1, 2, 3)), cyc(3, (1, 2, 3))) == ident(3)
# the subgroup {e, (1 2 3), (1 3 2)} of S_3 is closed under products, so its two 3-cycles generate it
C3 = {ident(3), cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))}
assert all(compose(p, q) in C3 for p in C3 for q in C3)
# with the single generator (1 2 3): (1 2 3) = (1 2 3)^4 and e = (1 2 3)^3
assert mul(3, *[cyc(3, (1, 2, 3))] * 4) == cyc(3, (1, 2, 3))
# with the single generator the length is determined modulo 3: (1 2 3)^k depends on k mod 3 only, distinct values
pw = [mul(3, *[cyc(3, (1, 2, 3))] * k) if k else ident(3) for k in range(9)]
assert all((pw[k] == pw[j]) == (k % 3 == j % 3) for k in range(9) for j in range(9))
# (1 2) and (1 2 3) generate S_3, and e = (1 2 3)^3 is a product of three of them as well as the empty product
gen_s3 = {ident(3)}
while True:
    grown = gen_s3 | {compose(g_, h_) for g_ in gen_s3 for h_ in (tr(3, 1, 2), cyc(3, (1, 2, 3)))}
    if grown == gen_s3:
        break
    gen_s3 = grown
assert gen_s3 == set(perms(3)) and pw[3] == ident(3)
done(U)

U = "grp.permutations.false-every-hom-from-sn-factors-through-the-sign"
# the identity map of S_3 is a homomorphism that is not constant on the fibres of sgn
assert sgn(ident(3)) == sgn(cyc(3, (1, 2, 3))) and ident(3) != cyc(3, (1, 2, 3))
done(U)

# ---------------------------------------------------------------- exercises
U = "x.grp.permutations.sign.01"
s1 = from_row((5, 2, 8, 1, 4, 7, 3, 6))
assert s1 == cyc(8, (1, 5, 4), (3, 8, 6, 7))
assert inv(s1) == 13 and ncycles(s1) == 3 and sgn(s1) == -1
assert mul(8, tr(8, 1, 4), tr(8, 1, 5), tr(8, 3, 7), tr(8, 3, 6), tr(8, 3, 8)) == s1
inv_pairs = [(i, j) for i in range(1, 9) for j in range(i + 1, 9) if s1[i] > s1[j]]
by_first = {}
for i, j in inv_pairs:
    by_first[i] = by_first.get(i, 0) + 1
assert by_first == {1: 4, 2: 1, 3: 5, 5: 1, 6: 2}
assert sum(1 for c_ in cycles(s1) if len(c_) % 2 == 0) == 1                  # (b): one cycle of even length
done(U)

U = "x.grp.permutations.sign.02"
even7 = [t for t in partitions(7) if type_sign(t) == 1]
assert sorted(even7) == sorted([(1,) * 7, (3, 1, 1, 1, 1), (2, 2, 1, 1, 1), (5, 1, 1), (4, 2, 1),
                                (3, 3, 1), (3, 2, 2), (7,)])
counts = {t: type_count(t) for t in even7}
assert counts == {(1,) * 7: 1, (3, 1, 1, 1, 1): 70, (2, 2, 1, 1, 1): 105, (5, 1, 1): 504,
                  (4, 2, 1): 630, (3, 3, 1): 280, (3, 2, 2): 210, (7,): 720}
assert sum(counts.values()) == 2520 == factorial(7) // 2
assert len(list(partitions(7))) == 15
done(U)

U = "x.grp.permutations.sign.03"
for n in range(1, 7):
    for p in perms(n):
        if order(p) % 2 == 1:
            assert sgn(p) == 1                                  # (a)
        assert sgn(compose(p, p)) == 1                          # (b)
        if sgn(compose(p, compose(p, p))) == -1:
            assert sgn(p) == -1                                 # (d)
assert sgn(compose(tr(3, 1, 2), tr(3, 2, 3))) == 1              # (c) witness
assert compose(tr(2, 1, 2), tr(2, 1, 2)) == ident(2) and sgn(tr(2, 1, 2)) == -1   # (c) fails in S_2 too
for n in range(2, 7):                                           # (c) fails for every n >= 2 checked
    assert any(sgn(p) == -1 for p in perms(n))
    assert all(sgn(compose(p, q_)) == 1 for p in perms(n) if sgn(p) == -1 for q_ in perms(n) if sgn(q_) == -1)
assert mul(3, tr(3, 1, 2), tr(3, 2, 3)) == cyc(3, (1, 2, 3))
for p in perms(4):                                              # (e)
    for g in perms(4):
        assert sgn(mul(4, g, p, inverse(g))) == sgn(p)
done(U)

U = "x.grp.permutations.sign.05"
assert inv(tr(2, 1, 2)) == 1 and inv(compose(tr(2, 1, 2), tr(2, 1, 2))) == 0
for n in range(1, 6):
    for p in perms(n):
        for q_ in perms(n):
            assert (inv(compose(p, q_)) - inv(p) - inv(q_)) % 2 == 0
done(U)

U = "x.grp.permutations.sign.06"
e3c = [cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))]
assert mul(3, e3c[0], e3c[1]) == ident(3) and mul(3, e3c[0], e3c[0], e3c[0]) == ident(3)
for n in range(3, 8):                                           # (b) fails for every n >= 3 checked
    c, ci = cyc(n, (1, 2, 3)), cyc(n, (1, 3, 2))
    assert mul(n, c, ci) == ident(n) == mul(n, c, c, c)
assert sgn(cyc(5, (1, 2, 3, 4))) == -1
assert sgn(cyc(3, (1, 2, 3))) == 1
done(U)

U = "x.grp.permutations.sign.07"
D4 = delta(4)
img = act(tr(4, 1, 2), D4)
assert expand(img + D4) == 0
pairs = [(i, j) for i in range(1, 5) for j in range(i + 1, 5)]
changed = [(i, j) for i, j in pairs if tr(4, 1, 2)[i] > tr(4, 1, 2)[j]]
assert changed == [(1, 2)]
for n in range(2, 9):
    for a, b in combinations(range(1, n + 1), 2):
        assert inv(tr(n, a, b)) == 2 * (b - a) - 1
instances(U, "the count 2(b-a)-1 for n <= 8")


def on_zn(n, f):
    """The permutation of Z/n given by f, as a permutation of {1, ..., n} (residue r is point r + 1)."""
    return (0,) + tuple(f(r) % n + 1 for r in range(n))


U = "x.grp.permutations.sign.08"
assert sgn(on_zn(10, lambda r: r + 1)) == -1 and ctype(on_zn(10, lambda r: r + 1)) == (10,)
m11, m12 = on_zn(11, lambda r: -r), on_zn(12, lambda r: -r)
assert ctype(m11) == (2,) * 5 + (1,) and sgn(m11) == -1
assert ctype(m12) == (2,) * 5 + (1, 1) and sgn(m12) == -1
m3 = on_zn(7, lambda r: 3 * r)
assert ctype(m3) == (6, 1) and sgn(m3) == -1
assert [r for r in (1, 3, 2, 6, 4, 5)] == [pow(3, k, 7) for k in range(6)]
aff = on_zn(9, lambda r: 2 * r + 1)
assert ctype(aff) == (6, 2, 1) and sgn(aff) == 1
orbit, r = [], 0
for _ in range(6):
    orbit.append(r)
    r = (2 * r + 1) % 9
assert orbit == [0, 1, 3, 7, 6, 4] and r == 0
assert (2 * 2 + 1) % 9 == 5 and (2 * 5 + 1) % 9 == 2 and (2 * 8 + 1) % 9 == 8
done(U)

U = "x.grp.permutations.sign.09"
def types_with(n, cond):
    return [t for t in partitions(n) if cond(t)]


even_order6 = {n: types_with(n, lambda t: lcm(*t) == 6 and type_sign(t) == 1) for n in range(1, 8)}
assert all(not even_order6[n] for n in range(1, 7)) and even_order6[7] == [(3, 2, 2)]
a9 = cyc(7, (1, 2, 3), (4, 5), (6, 7))
assert order(a9) == 6 and sgn(a9) == 1
d9 = cyc(6, (1, 2, 3, 4), (5, 6))
assert order(d9) == 4 and sgn(d9) == 1
p9 = cyc(5, (1, 2, 3), (4, 5))
assert order(p9) == 6 and sgn(p9) == -1
assert mul(3, tr(3, 1, 2), tr(3, 2, 3)) == cyc(3, (1, 2, 3))
even_order4 = {n: types_with(n, lambda t: lcm(*t) == 4 and type_sign(t) == 1) for n in range(1, 7)}
assert all(not even_order4[n] for n in range(1, 6)) and even_order4[6] == [(4, 2)]
done(U)

U = "x.grp.permutations.sign.10"
shuffle = (0,) + tuple((2 * i % 51 if i < 51 else 51) + 1 for i in range(52))
assert sorted(len(c) for c in cycles(shuffle)) == [1, 1, 2] + [8] * 6
assert sgn(shuffle) == -1
assert pow(2, 8, 51) == 1 and all(pow(2, k, 51) != 1 for k in range(1, 8))
assert (2 * 17) % 51 == 34 and (2 * 34) % 51 == 17
assert sum(1 for r in range(1, 51) if r % 3 and r % 17) == 32
assert sum(1 for r in range(1, 51) if r % 3 == 0 and r % 17) == 16
assert [r for r in range(1, 51) if r % 3 == 0 and r % 17] == [3 * k for k in range(1, 17)]
done(U)

U = "x.grp.permutations.sign.11"
for n in range(1, 7):
    N = n * (n - 1) // 2
    w = from_row(range(n, 0, -1))
    for p in perms(n):
        assert inv(inverse(p)) == inv(p)
        assert inv(compose(p, w)) == N - inv(p) == inv(compose(w, p))
instances(U, "inv of the inverse and of the products with the reversal, n <= 6")

U = "x.grp.permutations.sign.12"
G4 = perms(4)


def closure(gens, n):
    H = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        new = []
        for h in frontier:
            for g in gens:
                k = compose(g, h)
                if k not in H:
                    H.add(k)
                    new.append(k)
        frontier = new
    return frozenset(H)


subgroups = {closure([g, h], 4) for g in G4 for h in G4}
assert len(subgroups) == 30
for H in subgroups:
    ev = [h for h in H if sgn(h) == 1]
    if len(ev) < len(H):
        assert 2 * len(ev) == len(H)
        assert all(compose(a, b) in ev for a in ev for b in ev)
instances(U, "all 30 subgroups of S_4")

U = "x.grp.permutations.sign.14"
for n in range(2, 9):
    for a in range(1, n):
        for b in range(a + 1, n + 1):
            wd = [adj(n, i) for i in range(a, b - 1)]
            w_ = mul(n, *wd)
            assert w_[b - 1] == a and w_[b] == b
            assert mul(n, w_, adj(n, b - 1), inverse(w_)) == tr(n, a, b)
instances(U, "w s_(b-1) w^-1 = (a b) for n <= 8")

U = "x.grp.permutations.sign.15"
f = x1 + 2 * x2 + 3 * x3
sig, tau = tr(3, 1, 2), tr(3, 2, 3)
assert act(tau, f) == x1 + 3 * x2 + 2 * x3
assert act(sig, act(tau, f)) == 3 * x1 + x2 + 2 * x3
assert compose(sig, tau) == cyc(3, (1, 2, 3)) and compose(tau, sig) == cyc(3, (1, 3, 2))
assert act(compose(sig, tau), f) == 3 * x1 + x2 + 2 * x3
assert act(compose(tau, sig), f) == 2 * x1 + 3 * x2 + x3
assert act(compose(sig, tau), f) != act(compose(tau, sig), f)
done(U)


# groups for Exercise 16: C_12 and C_2 x C_2 additively, Q_8 as quaternions (a, b, c, d) = a + bi + cj + dk
def qmul(p, q_):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q_
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8 = [tuple(s_ * (1 if k == i else 0) for k in range(4)) for i in range(4) for s_ in (1, -1)]
C12 = list(range(12))
V4 = [(0, 0), (0, 1), (1, 0), (1, 1)]
targets = {"C12": (C12, lambda a, b: (a + b) % 12, 0),
           "V4": (V4, lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2), (0, 0)),
           "Q8": (Q8, qmul, (1, 0, 0, 0))}


def count_homs(n, elts, op, one):
    gens = [tr(n, 1, 2), cyc(n, tuple(range(1, n + 1)))] if n > 2 else [tr(n, 1, 2)]
    total = 0
    for imgs in product(elts, repeat=len(gens)):
        phi = {ident(n): one}
        frontier, ok = [ident(n)], True
        while frontier and ok:
            new = []
            for g in frontier:
                for x, X_ in zip(gens, imgs):
                    h = compose(x, g)
                    v = op(X_, phi[g])
                    if h in phi:
                        if phi[h] != v:
                            ok = False
                            break
                    else:
                        phi[h] = v
                        new.append(h)
                if not ok:
                    break
            frontier = new
        total += ok
    return total


U = "x.grp.permutations.sign.16"
for n in (2, 3, 4):
    got = {name: count_homs(n, *spec) for name, spec in targets.items()}
    assert got == {"C12": 2, "V4": 4, "Q8": 2}
    for m in range(1, 9):
        Cm = (list(range(m)), lambda a, b, m=m: (a + b) % m, 0)
        assert count_homs(n, *Cm) == (2 if m % 2 == 0 else 1)
assert [q_ for q_ in Q8 if qmul(q_, q_) == (1, 0, 0, 0)] == [(1, 0, 0, 0), (-1, 0, 0, 0)]
instances(U, "the counts for n = 2, 3, 4 by building each homomorphism from generator images")

U = "x.grp.permutations.sign.17"
for n in range(2, 8):
    subsets = list(combinations(range(1, n + 1), 2))
    index = {s_: i + 1 for i, s_ in enumerate(subsets)}

    def induced(p):
        return (0,) + tuple(index[tuple(sorted((p[a], p[b])))] for a, b in subsets)

    t12 = induced(tr(n, 1, 2))
    assert ctype(t12).count(2) == n - 2 and sgn(t12) == (-1) ** n
    if n <= 5:
        for p in perms(n):
            assert sgn(induced(p)) == sgn(p) ** (n - 2)
for n, k in ((5, 2), (6, 3), (7, 3), (6, 2)):
    subsets = list(combinations(range(1, n + 1), k))
    index = {s_: i + 1 for i, s_ in enumerate(subsets)}
    t12 = (0,) + tuple(index[tuple(sorted(tr(n, 1, 2)[a] for a in s_))] for s_ in subsets)
    assert ctype(t12).count(2) == comb(n - 2, k - 1)
instances(U, "the induced permutation of 2-subsets for n <= 7, and the k-subset remark for four cases")

U = "x.grp.permutations.sign.18"
assert sgn(tr(16, 14, 15)) == -1
# a move swaps the blank with a neighbour: the two cells have (row + column) of opposite parity
cells = {(r, c) for r in range(4) for c in range(4)}
for (r, c) in cells:
    for (r2, c2) in ((r + 1, c), (r, c + 1)):
        if (r2, c2) in cells:
            assert (r + c) % 2 != (r2 + c2) % 2
instances(U, "the parity facts used for the 4 x 4 board")

U = "x.grp.permutations.sign.19"
e1 = x1 + x2 + x3
e2 = x1 * x2 + x1 * x3 + x2 * x3
e3_ = x1 * x2 * x3
g = x1 ** 2 * x2 + x2 ** 2 * x3 + x3 ** 2 * x1
for p in perms(3):
    assert expand(act(p, D3 ** 2) - D3 ** 2) == 0
    assert (expand(act(p, g) - g) == 0) == (sgn(p) == 1)
    assert (expand(act(p, D3) - D3) == 0) == (sgn(p) == 1)
assert expand(g - (e1 * e2 - 3 * e3_ - D3) / 2) == 0
assert expand(D3 ** 2 - (e1 ** 2 * e2 ** 2 - 4 * e2 ** 3 - 4 * e1 ** 3 * e3_ + 18 * e1 * e2 * e3_ - 27 * e3_ ** 2)) == 0
instances(U, "n = 3: Delta^2 symmetric, g and Delta fixed exactly by the even permutations, g = (e1 e2 - 3 e3 - Delta)/2")

U = "x.grp.permutations.sign.20"
y = symbols("y")
for n in range(1, 7):
    lhs = sum(sgn(p) * y ** ncycles(p) for p in perms(n))
    assert expand(lhs - sprod([y - i for i in range(n)])) == 0
    rising = sum(y ** ncycles(p) for p in perms(n))
    assert expand(rising - sprod([y + i for i in range(n)])) == 0
instances(U, "both identities for n <= 6")

U = "x.grp.permutations.sign.21"
for p_ in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
    squares_ = {r * r % p_ for r in range(1, p_)}
    for a in range(1, p_):
        mu = (0,) + tuple((a * r) % p_ for r in range(1, p_))   # point r is the residue r
        assert sorted(mu[1:]) == list(range(1, p_))
        assert (sgn(mu) == 1) == (a in squares_)
instances(U, "Zolotarev's lemma for the odd primes up to 31")

# the rule with sigma^-1, mentioned in the "Where else" of Exercise 15, is a right action
def act_inv(p, f):
    return act(inverse(p), f)


for s_ in perms(3):
    for t_ in perms(3):
        assert expand(act_inv(s_, act_inv(t_, f)) - act_inv(compose(t_, s_), f)) == 0
instances("x.grp.permutations.sign.15", "the rule with sigma^-1 satisfies sigma.(tau.f) = (tau sigma).f on S_3")
