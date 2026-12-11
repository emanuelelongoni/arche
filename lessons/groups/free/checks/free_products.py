"""Checks of the concrete claims in 11-free-products.md.

Run from the cluster directory: python3 checks/free_products.py
Plain Python; no third-party package is needed.

Conventions, as in the lesson:
- A factor group is a small object with an identity, a product and an inverse:
  Cyc(n) is the cyclic group of order n written additively on 0..n-1, Cyc(0) is Z,
  PermGroup is a finite group of permutations (tuples on 0..n-1, composed right to
  left: mul(p, q)(i) = p(q(i))).
- A letter is a pair (i, x): x is an element of the factor with index i.  A sequence
  is a tuple of letters.  A sequence is reduced if no letter is an identity and no
  two neighbours have the same index.
- The script proves no general statement.  Where a claim is about an infinite group
  it is tested on all sequences up to a stated length; the Check record and the
  doubts file say which claims are tested in that way only.
"""
from fractions import Fraction
from itertools import product, permutations


def done(unit, note=""):
    print("ok", unit + (" " + note if note else ""))


# ---------------------------------------------------------------------------
# Factor groups


class Cyc:
    """Cyclic group of order n (n = 0: the integers), written additively."""

    def __init__(self, n):
        self.n = n
        self.e = 0
        self.elements = list(range(n)) if n else None

    def mul(self, x, y):
        return (x + y) % self.n if self.n else x + y

    def inv(self, x):
        return (-x) % self.n if self.n else -x

    def order(self, x):
        if x == 0:
            return 1
        if not self.n:
            return None
        k, y = 1, x
        while y != 0:
            y = (y + x) % self.n
            k += 1
        return k


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def closure(gens, cap=None):
    n = len(gens[0])
    e = tuple(range(n))
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = pmul(g, x)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
                    if cap is not None and len(seen) > cap:
                        return seen
        frontier = new
    return seen


def perm_order(p):
    e = tuple(range(len(p)))
    k, y = 1, p
    while y != e:
        y = pmul(p, y)
        k += 1
    return k


class PermGroup:
    def __init__(self, gens):
        self.elements = sorted(closure(gens))
        self.e = tuple(range(len(gens[0])))

    def mul(self, x, y):
        return pmul(x, y)

    def inv(self, x):
        return pinv(x)

    def order(self, x):
        return perm_order(x)


def cyc(n, *cycles):
    """Permutation on 0..n-1 from cycles written with points 1..n."""
    p = list(range(n))
    for c in cycles:
        for j, x in enumerate(c):
            p[x - 1] = c[(j + 1) % len(c)] - 1
    return tuple(p)


# ---------------------------------------------------------------------------
# Sequences, rewriting, the group of reduced sequences


class FreeProduct:
    def __init__(self, factors):
        self.f = factors

    def is_reduced(self, w):
        return all(x != self.f[i].e for i, x in w) and all(
            w[j][0] != w[j + 1][0] for j in range(len(w) - 1)
        )

    def steps(self, w):
        """All one-step rewrites: delete an identity letter, or merge two neighbours
        with the same index."""
        out = []
        for j, (i, x) in enumerate(w):
            if x == self.f[i].e:
                out.append(w[:j] + w[j + 1:])
            if j + 1 < len(w) and w[j + 1][0] == i:
                out.append(w[:j] + ((i, self.f[i].mul(x, w[j + 1][1])),) + w[j + 2:])
        return out

    def irreducible_forms(self, w, memo):
        if w in memo:
            return memo[w]
        s = self.steps(w)
        if not s:
            res = frozenset([w])
        else:
            res = frozenset().union(*(self.irreducible_forms(v, memo) for v in s))
        memo[w] = res
        return res

    def act(self, letter, r):
        """sigma_i(g) on a reduced sequence r: merge into the first term, or put in front."""
        i, g = letter
        G = self.f[i]
        if r and r[0][0] == i:
            y, rest = r[0][1], r[1:]
        else:
            y, rest = G.e, r
        z = G.mul(g, y)
        return rest if z == G.e else ((i, z),) + rest

    def sigma(self, w, r=()):
        for letter in reversed(w):
            r = self.act(letter, r)
        return r

    def rho(self, w):
        return self.sigma(w)

    def mul(self, u, v):
        return self.sigma(u, v)

    def inv(self, u):
        return tuple((i, self.f[i].inv(x)) for i, x in reversed(u))

    def power(self, u, n):
        r = ()
        for _ in range(n):
            r = self.mul(u, r)
        return r

    def reduced_of_length(self, k, window=None):
        """All reduced sequences of length k.  For an infinite factor, its non-identity
        elements are taken from `window`."""
        nonid = []
        for i, G in enumerate(self.f):
            els = G.elements if G.elements is not None else window
            nonid.append([(i, x) for x in els if x != G.e])
        res = [()]
        for _ in range(k):
            res = [w + (l,) for w in res for i in range(len(self.f)) for l in nonid[i]
                   if not w or w[-1][0] != i]
        return res

    def ball(self, k, window=None):
        return [w for j in range(k + 1) for w in self.reduced_of_length(j, window)]

    def cyclic_reduction(self, w):
        """Conjugate w until its length is at most 1 or its ends have different indices.
        Returns (c, u) with w = u c u^-1 in the group."""
        u = ()
        while len(w) >= 2 and w[0][0] == w[-1][0]:
            first = (w[0],)
            u = self.mul(u, first)
            w = self.mul(self.inv(first), self.mul(w, first))
        return w, u

    def order(self, w, bound=8):
        """Order of w, or None for infinite, decided as in the theorem on torsion."""
        c, _ = self.cyclic_reduction(w)
        if len(c) == 0:
            return 1
        if len(c) == 1:
            return self.f[c[0][0]].order(c[0][1])
        for n in range(1, bound):
            assert len(self.power(c, n)) == n * len(c)
        return None


C2C3 = FreeProduct([Cyc(2), Cyc(3)])
C2C2 = FreeProduct([Cyc(2), Cyc(2)])
C3C3 = FreeProduct([Cyc(3), Cyc(3)])
ZC2 = FreeProduct([Cyc(0), Cyc(2)])
A, B, B2 = (0, 1), (1, 1), (1, 2)          # a, b, b^2 in C_2 * C_3
S, T = (0, 1), (1, 1)                      # s, t in C_2 * C_2


def check_normal_form():
    # every sequence (identity letters allowed) of length <= L has exactly one
    # irreducible form, it equals sigma_w applied to the empty sequence, and it is reduced
    for P, L in ((C2C3, 6), (C2C2, 7), (C3C3, 5)):
        letters = [(i, x) for i, G in enumerate(P.f) for x in G.elements]
        memo = {}
        count = 0
        for k in range(L + 1):
            for w in product(letters, repeat=k):
                forms = P.irreducible_forms(w, memo)
                assert len(forms) == 1
                (r,) = forms
                assert P.is_reduced(r) and r == P.sigma(w)
                count += 1
        # sigma_i is a homomorphism of the factor into the permutations of reduced sequences
        for r in P.ball(4):
            for i, G in enumerate(P.f):
                assert P.act((i, G.e), r) == r
                for g in G.elements:
                    for h in G.elements:
                        assert P.act((i, g), P.act((i, h), r)) == P.act((i, G.mul(g, h)), r)
            assert P.sigma(r) == r                      # sigma_r(empty) = r
            assert P.mul(r, P.inv(r)) == () == P.mul(P.inv(r), r)
        # associativity, on all triples of reduced sequences of length <= 3
        small = P.ball(3)
        for u in small:
            for v in small:
                uv = P.mul(u, v)
                for w in small:
                    assert P.mul(uv, w) == P.mul(u, P.mul(v, w))
    # a factor that is infinite, and identity letters of two factors kept apart
    win = [-2, -1, 1, 2, 3]
    letters = [(0, x) for x in win + [0]] + [(1, 0), (1, 1)]
    memo = {}
    for k in range(5):
        for w in product(letters, repeat=k):
            forms = ZC2.irreducible_forms(w, memo)
            assert len(forms) == 1 and next(iter(forms)) == ZC2.sigma(w)
    done("grp.free.free-product-normal-form", "instances: all sequences up to a length in C2*C3, C2*C2, C3*C3, Z*C2")
    done("grp.free.free-product-normal-form.proof-van-der-waerden-action", "instances")
    done("grp.free.free-product-normal-form.proof-diamond-lemma", "instances")
    # the three overlaps of the diamond proof, on every triple of letters of C3 * C3
    P = C3C3
    for i in (0, 1):
        G = P.f[i]
        for g in G.elements:
            assert (i, G.mul(G.e, g)) == (i, g) == (i, G.mul(g, G.e))
            for h in G.elements:
                for k in G.elements:
                    assert G.mul(G.mul(g, h), k) == G.mul(g, G.mul(h, k))


# ---------------------------------------------------------------------------


def involutions_or_e(G):
    return [x for x in G.elements if G.mul(x, x) == G.e]


def cube_roots(G):
    return [x for x in G.elements if G.mul(x, G.mul(x, x)) == G.e]


S3 = PermGroup([cyc(3, (1, 2)), cyc(3, (1, 2, 3))])
S4 = PermGroup([cyc(4, (1, 2)), cyc(4, (1, 2, 3, 4))])
A4 = PermGroup([cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
A5 = PermGroup([cyc(5, (1, 2, 3)), cyc(5, (1, 2, 3, 4, 5))])


def check_pair():
    assert len(S3.elements) == 6
    sq = involutions_or_e(S3)
    assert len(sq) == 4
    pairs = [(a, b) for a in sq for b in sq]
    commuting = [(a, b) for a, b in pairs if pmul(a, b) == pmul(b, a)]
    assert len(pairs) == 16 and len(commuting) == 10
    a, b = cyc(3, (1, 2)), cyc(3, (2, 3))
    assert pmul(a, b) == cyc(3, (1, 2, 3)) and pmul(b, a) == cyc(3, (1, 3, 2))
    # value of the alternating word s t s t s under s -> a, t -> b
    v = S3.e
    for x in (a, b, a, b, a):
        v = pmul(v, x)
    assert v == cyc(3, (2, 3))      # (ab)^2 a = (1 3 2)(1 2) = (2 3)
    assert perm_order(pmul(a, b)) == 3
    done("grp.free.pair-commuting-pairs-and-all-pairs")


def check_examples():
    P = C2C3
    u = (A, B, A, B2)
    v = (B, A, B)
    assert P.mul(u, v) == (A, B2)
    assert P.inv(u) == (B, A, B2, A)
    assert P.mul(u, P.inv(u)) == ()
    # the steps shown in the example
    w = u + v
    assert w == (A, B, A, B2, B, A, B)
    w1 = (A, B, A, (1, 0), A, B)
    assert w1 in P.steps(w)
    w2 = (A, B, A, A, B)
    assert w2 in P.steps(w1)
    w3 = (A, B, (0, 0), B)
    assert w3 in P.steps(w2)
    w4 = (A, B, B)
    assert w4 in P.steps(w3)
    assert (A, B2) in P.steps(w4)
    Q = ZC2
    c = (1, 1)
    u = ((0, 2), c, (0, -3))
    v = ((0, 3), c, (0, 1))
    assert Q.mul(u, v) == ((0, 3),)
    assert Q.inv(u) == ((0, 3), c, (0, -2))
    assert Q.mul(v, u) == ((0, 3), c, (0, 3), c, (0, -3))
    # counts of reduced sequences by length in C2 * C3: 1, 3, 4, 6, 8, 12, 16
    assert [len(P.reduced_of_length(k)) for k in range(7)] == [1, 3, 4, 6, 8, 12, 16]
    assert [len(C2C2.reduced_of_length(k)) for k in range(5)] == [1, 2, 2, 2, 2]
    done("grp.free.eg-multiplying-reduced-sequences")

    # C2 * C2 and the symmetries of Z: s -> x |-> -x, t -> x |-> 1 - x, as pairs (m, c): x |-> m x + c
    def comp(f, g):
        return (f[0] * g[0], f[0] * g[1] + f[1])

    rho0, rho1 = (-1, 0), (-1, 1)
    images = {}
    third = Fraction(1, 3)
    for w in C2C2.ball(14):
        f = (1, 0)
        x = third
        for (i, _) in reversed(w):
            x = -x if i == 0 else 1 - x
            if i == 0:
                assert x < 0                       # after s the point is in A
            else:
                assert x > Fraction(1, 2)          # after t the point is in B
        for (i, _) in w:
            f = comp(f, rho0 if i == 0 else rho1)
        assert f[0] * third + f[1] == x
        assert (f == (1, 0)) == (w == ())
        assert f not in images
        images[f] = w
        # the formulas for the four families of alternating words
        k = len(w) // 2
        if len(w) % 2 == 0:
            assert f == ((1, -k) if (w and w[0] == S) else (1, k))
        else:
            assert f == ((-1, -k) if w[0] == S else (-1, k + 1))
    done("grp.free.eg-alternating-words-and-symmetries-of-the-integers")
    done("grp.free.infinite-dihedral-as-free-product.proof-reflections-play-ping-pong", "alternating words of length <= 14")
    done("grp.free.infinite-dihedral-as-free-product", "alternating words of length <= 14")

    # homomorphisms out of C2 * C3
    a, b = cyc(3, (1, 2)), cyc(3, (1, 2, 3))
    assert len(closure([a, b])) == 6
    ab = pmul(a, b)
    assert ab == cyc(3, (2, 3)) and perm_order(ab) == 2
    # value of (a, b, a, b^2) is a b a b^2
    val = pmul(pmul(a, b), pmul(a, pmul(b, b)))
    assert val == cyc(3, (1, 2, 3))
    assert pmul(pmul(a, b), pmul(a, b)) == S3.e
    # into C6: a -> 3, b -> 2
    C6 = Cyc(6)
    assert C6.order(3) == 2 and C6.order(2) == 3 and C6.order(5) == 6 and (3 + 2) % 6 == 5
    assert (3 + 2 + 3 + 4) % 6 == 0        # a b a b^2 -> 0
    done("grp.free.eg-homomorphisms-out-of-c2-c3")

    # elements of finite order in C2 * C3
    counts = {}
    for w in P.ball(8):
        o = P.order(w)
        c, u = P.cyclic_reduction(w)
        assert P.mul(u, P.mul(c, P.inv(u))) == w
        assert len(c) <= 1 or c[0][0] != c[-1][0]
        if o is not None and o > 1:
            assert o in (2, 3) and len(w) % 2 == 1
            assert (o == 2) == (c == (A,))
            assert (o == 3) == (c in ((B,), (B2,)))
            assert P.power(w, o) == ()
        if o is None:
            assert all(P.power(w, n) != () for n in range(1, 7))
        counts.setdefault(len(w), [0, 0, 0])
        if o in (2, 3):
            counts[len(w)][o - 1] += 1
        elif o is None:
            counts[len(w)][0] += 1
    # by length: (infinite order, order 2, order 3)
    # by length: [infinite order, order 2, order 3]; the identity is counted nowhere
    assert counts[0] == [0, 0, 0] and counts[1] == [0, 1, 2] and counts[2] == [4, 0, 0]
    assert counts[3] == [2, 2, 2] and counts[4] == [8, 0, 0] and counts[5] == [6, 2, 4]
    assert counts[6] == [16, 0, 0] and counts[7] == [16, 4, 4]
    assert [len(P.reduced_of_length(k)) for k in range(8)] == [1, 3, 4, 6, 8, 12, 16, 24]
    # the length-3 table
    for w3, c3 in (((A, B, A), (B,)), ((A, B2, A), (B2,)), ((B, A, B2), (A,)), ((B2, A, B), (A,)),
                   ((B, A, B), (A, B2)), ((B2, A, B2), (A, B))):
        assert P.cyclic_reduction(w3)[0] == c3
    assert P.order((A, B, A)) == 3 and P.order((B, A, B2)) == 2 and P.order((A, B)) is None
    assert P.order((B, A, B)) is None and P.cyclic_reduction((B, A, B))[0] == (A, B2)
    done("grp.free.eg-finite-order-in-c2-c3", "ball of radius 8")
    done("grp.free.torsion-in-free-products", "instances: ball of radius 8 in C2*C3")
    done("grp.free.torsion-in-free-products.proof-cyclically-reduce-the-sequence", "instances")

    # V4 with its two inclusions is not a free product: the pair (1 2), (2 3) does not factor
    V = [(x, y) for x in (0, 1) for y in (0, 1)]
    target = S3.elements
    good = 0
    for f in product(target, repeat=4):
        m = dict(zip(V, f))
        if all(pmul(m[p], m[q]) == m[((p[0] + q[0]) % 2, (p[1] + q[1]) % 2)] for p in V for q in V):
            if m[(1, 0)] == cyc(3, (1, 2)) and m[(0, 1)] == cyc(3, (2, 3)):
                good += 1
    assert good == 0
    done("grp.free.eg-direct-product-is-not-a-free-product")


def reduce_free(w):
    out = []
    for ch in w:
        if out and out[-1] == ch.swapcase():
            out.pop()
        else:
            out.append(ch)
    return "".join(out)


def check_free_groups():
    # Z * Z against reduced words in x, y: a reduced sequence (x^2, y^-1, x) <-> word xxYx
    P = FreeProduct([Cyc(0), Cyc(0)])

    def to_word(r):
        return "".join(("xy"[i] if n > 0 else "XY"[i]) * abs(n) for i, n in r)

    win = [-2, -1, 1, 2]
    ball = P.ball(3, win)
    words = {to_word(r) for r in ball}
    assert len(words) == len(ball)
    for r in ball:
        assert reduce_free(to_word(r)) == to_word(r)
    for u in ball[:60]:
        for v in ball[:60]:
            assert to_word(P.mul(u, v)) == reduce_free(to_word(u) + to_word(v))
    done("grp.free.eg-free-groups-as-free-products", "Z*Z against reduced words, a sample")
    done("grp.free.free-product-presentation", "instance: Z*Z and F_2 on a sample")


def retract(P, i, w):
    G = P.f[i]
    v = G.e
    for j, x in w:
        if j == i:
            v = G.mul(v, x)
    return v


def check_factors_embed():
    for P in (C2C3, C3C3):
        ball = P.ball(4)
        for i in (0, 1):
            G = P.f[i]
            for u in ball:
                for v in ball:
                    assert retract(P, i, P.mul(u, v)) == G.mul(retract(P, i, u), retract(P, i, v))
            for g in G.elements:
                assert retract(P, i, ((i, g),) if g != G.e else ()) == g
                assert retract(P, 1 - i, ((i, g),) if g != G.e else ()) == P.f[1 - i].e
        # the map to the direct product: a commutator of non-identity elements of the two
        # factors is in the kernel and is not the identity
        for g in P.f[0].elements[1:]:
            for h in P.f[1].elements[1:]:
                x, y = ((0, g),), ((1, h),)
                c = P.mul(P.mul(x, y), P.mul(P.inv(x), P.inv(y)))
                assert len(c) == 4
                assert retract(P, 0, c) == 0 and retract(P, 1, c) == 0
    done("grp.free.free-product-factors-embed", "instances: balls of radius 4 in C2*C3 and C3*C3")
    done("grp.free.free-product-factors-embed.proof-retract-onto-a-factor", "instances")


def check_false_statements():
    P = C2C2
    st = (S, T)
    assert all(len(P.power(st, n)) == 2 * n for n in range(1, 12))
    done("grp.free.false-free-product-of-finite-groups-is-finite")
    sts = (S, T, S)
    assert P.power(sts, 2) == () and P.is_reduced(sts) and len(sts) == 3
    assert P.mul(P.mul((S,), (T,)), P.inv((S,))) == sts
    done("grp.free.false-finite-order-elements-lie-in-the-factors")
    Z2 = FreeProduct([Cyc(0), Cyc(0)])
    x, y = ((0, 1),), ((1, 1),)
    assert Z2.mul(x, y) != Z2.mul(y, x)
    for Q in (C2C2, C2C3):
        g, h = ((0, 1),), ((1, 1),)
        assert Q.mul(g, h) != Q.mul(h, g)
    done("grp.free.false-free-product-is-direct-product")
    # <st> is infinite cyclic; C2 * C2 is not: it has an element of order 2
    assert P.order(st) is None and P.order((S,)) == 2
    done("grp.free.false-subgroups-of-free-products-are-free-products-of-subgroups")
    assert C2C3.order((A,)) == 2 and C2C3.order((B,)) == 3
    done("grp.free.false-free-product-of-cyclic-groups-is-free")
    # the canonical map to the direct product kills a non-identity element
    c = C2C3.mul(C2C3.mul((A,), (B,)), C2C3.mul((A,), (B2,)))
    assert c == (A, B, A, B2) and retract(C2C3, 0, c) == 0 and retract(C2C3, 1, c) == 0
    # S3 is generated by (1 2) and (1 2 3), which meet trivially, and [a, b, a, b] has value e
    a, b = cyc(3, (1, 2)), cyc(3, (1, 2, 3))
    assert len(closure([a, b])) == 6 and set(closure([a])) & set(closure([b])) == {S3.e}
    ab = pmul(a, b)
    assert ab == cyc(3, (2, 3)) and pmul(ab, ab) == S3.e
    done("grp.free.false-trivial-intersection-and-generation-suffice")


# ---------------------------------------------------------------------------
# Quotients of C2 * C3: normal subgroups of index n, by enumerating regular actions


def regular_actions(n):
    """All pairs (a, b) of permutations of 0..n-1 with a a fixed-point-free involution,
    b fixed-point-free of order 3, generating a group that acts regularly, one for each
    class under relabelling.  Points are numbered in the order in which a search from
    point 0 meets them (slots a, b, b^-1 of each point in turn), so each transitive
    action with base point 0 is produced exactly once; for a regular action all base
    points give the same labelled pair."""
    res = []
    a = [None] * n
    b = [None] * n
    bi = [None] * n

    def rec(p, used):
        # fill the slots of point p
        if p == n:
            if used == n:
                gens = [tuple(a), tuple(b)]
                if len(closure(gens, cap=n)) == n:
                    res.append((tuple(a), tuple(b)))
            return
        if p >= used:
            return                      # the action closed up on fewer than n points
        if a[p] is None:
            cands = [q for q in range(used) if q != p and a[q] is None]
            if used < n:
                cands.append(used)
            for q in cands:
                a[p], a[q] = q, p
                rec_b(p, max(used, q + 1))
                a[p], a[q] = None, None
        else:
            rec_b(p, used)

    def rec_b(p, used):
        if b[p] is not None:
            rec(p + 1, used)
            return
        cq = [q for q in range(used) if q != p and b[q] is None]
        if used < n:
            cq.append(used)
        for q in cq:
            used1 = max(used, q + 1)
            cr = [r for r in range(used1) if r not in (p, q) and b[r] is None]
            if used1 < n:
                cr.append(used1)
            for r in cr:
                b[p], b[q], b[r] = q, r, p
                bi[q], bi[r], bi[p] = p, q, r
                rec(p + 1, max(used1, r + 1))
                b[p], b[q], b[r] = None, None, None
                bi[q], bi[r], bi[p] = None, None, None

    rec(0, 1)
    return res


def is_iso_by_generators(g1, g2):
    """Does g1[k] -> g2[k] extend to an isomorphism of the groups generated?"""
    e1, e2 = tuple(range(len(g1[0]))), tuple(range(len(g2[0])))
    m = {e1: e2}
    frontier = [e1]
    while frontier:
        new = []
        for x in frontier:
            for k in range(len(g1)):
                y, z = pmul(g1[k], x), pmul(g2[k], m[x])
                if y in m:
                    if m[y] != z:
                        return False
                else:
                    m[y] = z
                    new.append(y)
        frontier = new
    return len(set(m.values())) == len(m) == len(closure(g2))


def direct(p, q):
    """p on 0..m-1 and q on 0..n-1 as one permutation of 0..m+n-1."""
    m = len(p)
    return tuple(p) + tuple(m + x for x in q)


def check_quotients():
    e2, t2 = (0, 1), (1, 0)
    e3, c3 = (0, 1, 2), (1, 2, 0)
    id3, id4 = S3.e, A4.e
    models = {
        "C6": [direct(t2, e3), direct(e2, c3)],
        "S3": [cyc(3, (1, 2)), cyc(3, (1, 2, 3))],
        "A4": [cyc(4, (1, 2), (3, 4)), cyc(4, (1, 2, 3))],
        "C3xS3": [direct(e3, cyc(3, (1, 2))), direct(c3, cyc(3, (1, 2, 3)))],
        "S4": [cyc(4, (1, 2)), cyc(4, (2, 3, 4))],
        "C2xA4": [direct(t2, cyc(4, (1, 2), (3, 4))), direct(e2, cyc(4, (1, 2, 3)))],
    }
    orders = {"C6": 6, "S3": 6, "A4": 12, "C3xS3": 18, "S4": 24, "C2xA4": 24}
    gen_pairs = {}
    for name, (a, b) in models.items():
        G = sorted(closure([a, b]))
        assert len(G) == orders[name], name
        e = G[0].__class__(range(len(a)))
        pairs = [(x, y) for x in G for y in G
                 if pmul(x, x) == e and pmul(y, pmul(y, y)) == e and len(closure([x, y], cap=len(G))) == len(G)]
        gen_pairs[name] = pairs
    assert {k: len(v) for k, v in gen_pairs.items()} == {
        "C6": 2, "S3": 6, "A4": 24, "C3xS3": 12, "S4": 24, "C2xA4": 24}
    expected = {6: ["C6", "S3"], 12: ["A4"], 18: ["C3xS3"], 24: ["C2xA4", "S4"]}
    for n in (6, 12, 18, 24):
        found = []
        for (a, b) in regular_actions(n):
            names = [name for name in expected[n]
                     if any(is_iso_by_generators([a, b], [x, y]) for x, y in gen_pairs[name])]
            assert len(names) == 1
            found.append(names[0])
        assert sorted(found) == expected[n], (n, found)
    done("x.grp.free.free-products.13", "normal subgroups of index 6, 12, 18, 24 with a, b not in them")
    # groups of order at most 12 that are not quotients: no generating pair (x, y) with x^2 = y^3 = e
    r, s = cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))
    D6 = closure([r, s])
    assert len(D6) == 12
    e = tuple(range(6))
    assert not any(len(closure([x, y], cap=12)) == 12 for x in D6 for y in D6
                   if pmul(x, x) == e and pmul(y, pmul(y, y)) == e)
    # A5 is a quotient
    a, b = cyc(5, (1, 2), (3, 4)), cyc(5, (1, 3, 5))
    assert len(closure([a, b])) == 60
    # the generating pairs named in the solution
    assert len(closure([cyc(4, (1, 2), (3, 4)), cyc(4, (1, 2, 3))])) == 12
    assert len(closure([cyc(4, (1, 2)), cyc(4, (2, 3, 4))])) == 24
    x, y = models["C3xS3"]
    assert len(closure([x, y])) == 18
    x, y = models["C2xA4"]
    assert len(closure([x, y])) == 24
    # numbers of normal subgroups of each index found, as quoted in the solution
    assert [len(regular_actions(n)) for n in (6, 12, 18, 24)] == [2, 1, 1, 2]
    # no other group of order <= 12 with a generating pair: D4, Q8 have no element of order 3;
    # D5 has none either; the dicyclic group of order 12 has one involution, which is central
    done("x.grp.free.free-products.13", "generating pairs and counts")


def count_homs(G):
    sq, cu = involutions_or_e(G), cube_roots(G)
    n = len(G.elements)
    onto = sum(1 for x in sq for y in cu if len(closure([x, y])) == n)
    return len(sq), len(cu), len(sq) * len(cu), onto


def check_exercises():
    P = C2C3
    # Exercise 1
    u, v = (B, A, B2, A), (A, B2, A, B)
    assert P.mul(u, v) == (B, A, B, A, B)
    assert P.inv(u) == (A, B, A, B2)
    assert P.mul(v, u) == (A, B2, A, B2, A, B2, A)
    assert (B, A, B2, (0, 0), B2, A, B) in P.steps(u + v)
    w = (B, A, B, A, B)
    c, cu_ = P.cyclic_reduction(w)
    assert c == (A, B, A, B2) and cu_ == (B,)
    assert P.mul(cu_, P.mul(c, P.inv(cu_))) == w
    assert P.mul(u, c) == ()
    c2, y2 = (B, A, B2, A), (B, A)
    assert P.mul(y2, P.mul(c2, P.inv(y2))) == w and c2[0][0] != c2[-1][0]
    done("x.grp.free.free-products.01")
    # Exercise 2
    assert P.order((A, B, A)) == 3
    assert P.order((B, A, B, A, B2)) == 3
    assert P.mul(P.inv((B,)), P.mul((B, A, B, A, B2), (B,))) == (A, B, A)
    assert P.mul((B, A), P.mul((B,), P.inv((B, A)))) == (B, A, B, A, B2)
    assert P.order((B, A, B2, A, B)) is None
    assert P.cyclic_reduction((B, A, B2, A, B))[0] == (A, B2, A, B2)
    assert P.order((B2, A, B, A, B2, A, B)) == 2
    assert P.mul(P.inv((B2,)), P.mul((B2, A, B, A, B2, A, B), (B2,))) == (A, B, A, B2, A)
    assert P.order((B, A, B2)) == 2
    assert C2C2.order((S, T, S, T, S)) == 2 and C2C2.order((S, T, S, T)) is None
    assert C2C2.cyclic_reduction((S, T, S, T, S))[0] in ((S,), (T,))
    assert C2C2.cyclic_reduction((S, T, S, T, S))[0] == (S,)
    c = (1, 1)
    assert ZC2.order(((0, 2), c, (0, -2))) == 2
    assert ZC2.order(((0, 2), c, (0, -1))) is None
    assert ZC2.cyclic_reduction(((0, 2), c, (0, -1)))[0] == (c, (0, 1))
    assert ZC2.order((c, (0, 1))) is None
    assert ZC2.order(((0, 5),)) is None
    done("x.grp.free.free-products.02")
    # Exercise 5
    assert count_homs(S3) == (4, 3, 12, 6)
    assert count_homs(S4) == (10, 9, 90, 24)
    assert count_homs(A4) == (4, 9, 36, 24)
    done("x.grp.free.free-products.05")
    # Exercise 6 and the centre: in the ball of radius 5, only the identity commutes with a and b
    for Q in (C2C3, C2C2, C3C3):
        g, h = ((0, 1),), ((1, 1),)
        central = [w for w in Q.ball(5) if Q.mul(w, g) == Q.mul(g, w) and Q.mul(w, h) == Q.mul(h, w)]
        assert central == [()]
    # Exercise 6 itself: non-identity elements of different factors do not commute, their
    # product has powers of length 2n, and with a trivial factor every reduced sequence has length <= 1
    for Q in (C2C3, C2C2, C3C3, FreeProduct([S3, Cyc(2)])):
        for g in Q.f[0].elements:
            for h in Q.f[1].elements:
                if g != Q.f[0].e and h != Q.f[1].e:
                    x, y = ((0, g),), ((1, h),)
                    assert Q.mul(x, y) == x + y != y + x == Q.mul(y, x)
                    assert all(len(Q.power(x + y, n)) == 2 * n for n in range(1, 7))
    for G in (Cyc(3), Cyc(4), S3):
        Q = FreeProduct([G, Cyc(1)])
        assert [len(Q.reduced_of_length(k)) for k in range(4)] == [1, len(G.elements) - 1, 0, 0]
    done("x.grp.free.free-products.06", "instances; and the centre in balls of radius 5")
    # Exercise 7: centralisers of elements of a factor
    S3C2 = FreeProduct([S3, Cyc(2)])
    ball = S3C2.ball(4)
    for g in S3.elements[1:]:
        cent = {w for w in ball if S3C2.mul(w, ((0, g),)) == S3C2.mul(((0, g),), w)}
        want = {((0, x),) if x != S3.e else () for x in S3.elements if pmul(x, g) == pmul(g, x)}
        assert cent == want
    cent = {w for w in C2C3.ball(7) if C2C3.mul(w, (B,)) == C2C3.mul((B,), w)}
    assert cent == {(), (B,), (B2,)}
    done("x.grp.free.free-products.07", "balls in S3*C2 and C2*C3")
    # Exercise 8: C2 * C2
    Q = C2C2
    for w in Q.ball(11):
        o = Q.order(w)
        assert (o == 2) == (len(w) % 2 == 1)
        if o == 2:
            c, _ = Q.cyclic_reduction(w)
            # the class is decided by the middle letter
            assert c == (w[len(w) // 2],)
    assert Q.mul((S,), Q.mul((T,), (S,))) == (S, T, S)

    def generated(gens, L):
        """Elements of length <= L reachable as products of the generators (each is its own
        inverse here) through elements of length <= L + 4."""
        seen = {()}
        frontier = [()]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = Q.mul(x, g)
                    if len(y) <= L + 4 and y not in seen:
                        seen.add(y)
                        new.append(y)
            frontier = new
        return {w for w in seen if len(w) <= L}

    L = 10
    ball = set(Q.ball(L))
    count = lambda w, l: sum(1 for x in w if x == l)
    assert generated([(S, T), (T, S)], L) == {w for w in ball if len(w) % 2 == 0}
    assert generated([(T,), (S, T, S)], L) == {w for w in ball if count(w, S) % 2 == 0}
    assert generated([(S,), (T, S, T)], L) == {w for w in ball if count(w, T) % 2 == 0}
    # the three kernels are different, and each has two cosets in the ball
    assert len({frozenset(k) for k in (generated([(S, T), (T, S)], L), generated([(T,), (S, T, S)], L),
                                      generated([(S,), (T, S, T)], L))}) == 3
    # alternating words in t and u = sts, written out, are reduced as written
    u = (S, T, S)
    for k in range(1, 7):
        for first in (0, 1):
            word = ()
            for j in range(k):
                word += (T,) if (j + first) % 2 == 0 else u
            assert Q.is_reduced(word) and Q.rho(word) == word != ()
    done("x.grp.free.free-products.08")
    # Exercise 9
    C6C2 = FreeProduct([Cyc(6), Cyc(2)])
    assert C6C2.order(((0, 1),)) == 6
    assert {P.order(w) for w in P.ball(8)} == {1, 2, 3, None}
    done("x.grp.free.free-products.09")
    # Exercise 14 (find the flaw): (s, t, s)^2 is not the concatenation
    assert Q.power((S, T, S), 2) == () and not Q.is_reduced((S, T, S, S, T, S))
    done("x.grp.free.free-products.14")
    # Exercise 16: finite-order elements are not in the kernel of the map to the direct product
    for w in P.ball(8):
        if P.order(w) in (2, 3):
            assert (retract(P, 0, w), retract(P, 1, w)) != (0, 0)
    # (b): in C2 * C2 the kernel is the set of powers of (st)^2
    for w in C2C2.ball(13):
        in_kernel = (retract(C2C2, 0, w), retract(C2C2, 1, w)) == (0, 0)
        assert in_kernel == (len(w) % 4 == 0)
    assert C2C2.mul(C2C2.mul((S,), (T,)), C2C2.mul((S,), (T,))) == (S, T, S, T)
    done("x.grp.free.free-products.16", "ball of radius 8 in C2*C3")
    # Exercise 17: in the model x |-> m x + c of the infinite dihedral group
    r = (S, T)

    def rpow(k):
        return Q.power(r, k) if k >= 0 else Q.power(Q.inv(r), -k)

    # every element is r^k or r^k s for exactly one k, and s r^k = r^-k s
    forms = {}
    for k in range(-8, 9):
        forms[rpow(k)] = (k, 0)
        forms[Q.mul(rpow(k), (S,))] = (k, 1)
        assert Q.mul((S,), rpow(k)) == Q.mul(rpow(-k), (S,))
    assert len(forms) == 34 and set(Q.ball(12)) <= set(forms)
    for n in range(1, 6):
        v = Q.mul(rpow(n), (S,))
        assert Q.mul(v, v) == () and Q.mul(v, (S,)) == rpow(n) and Q.mul((S,), v) == rpow(-n)
        Hn = generated([(S,), v], 12)
        assert Hn == {w for w in Q.ball(12) if forms[w][0] % n == 0}
        # the cosets r^j H_n, 0 <= j < n: every element of the ball of radius 8 lies in exactly one
        for w in Q.ball(8):
            assert sum(1 for j in range(n) if Q.mul(rpow(-j), w) in Hn) == 1
        # the map s -> s, t -> v sends different alternating words to different elements
        images = set()
        for w in Q.ball(12 // (2 * n + 1) + 1):
            img = ()
            for l in w:
                img = Q.mul(img, (S,) if l == S else v)
            assert (img == ()) == (w == ())
            images.add(img)
        assert len(images) == len(Q.ball(12 // (2 * n + 1) + 1))
    for m in range(1, 9):
        # the quotient by <r^m> has 2m elements: pairs (sign, c mod m)
        assert len({(sg, c % m) for sg in (1, -1) for c in range(-20, 20)}) == 2 * m
    # the normal subgroup generated by a reflection contains r^2: (r^{k+2} s)(r^k s) = r^2
    for k in range(-4, 5):
        f, g = (-1, k + 2), (-1, k)
        assert (f[0] * g[0], f[0] * g[1] + f[1]) == (1, 2)
    done("x.grp.free.free-products.17")
    # Exercise 18 (true or false): counts of homomorphisms into C3 and C5
    def homs_to_cyclic(orders, p):
        total = 1
        for m in orders:
            total *= sum(1 for x in range(p) if (m * x) % p == 0)
        return total
    assert homs_to_cyclic([2, 3], 3) == 3 and homs_to_cyclic([2, 5], 3) == 1
    assert homs_to_cyclic([2, 2], 2) == 4 and homs_to_cyclic([4], 2) == 2
    assert homs_to_cyclic([2, 2, 2], 2) == 8 and homs_to_cyclic([2, 4], 2) == 4
    done("x.grp.free.free-products.18")
    # Exercise 3: the dihedral images of C2 * C2: s -> reflection, t -> reflection in D_n
    for n in range(3, 8):
        r = tuple((i + 1) % n for i in range(n))
        s = tuple((-i) % n for i in range(n))
        t = pmul(r, s)
        assert pmul(s, s) == pmul(t, t) == tuple(range(n))
        assert len(closure([s, t])) == 2 * n and perm_order(pmul(s, t)) == n
    done("x.grp.free.free-products.03")
    # Exercise 10: generators.  C2 * C3 needs two generators (it is not cyclic: not abelian)
    assert P.mul((A,), (B,)) != P.mul((B,), (A,))
    # Exercise 4: (C2 * C3) * C2 and C2 * (C3 * C2): the same reduced sequences, a count
    P3 = FreeProduct([Cyc(2), Cyc(3), Cyc(2)])
    assert [len(P3.reduced_of_length(k)) for k in range(4)] == [1, 4, 10, 26]


if __name__ == "__main__":
    check_normal_form()
    check_pair()
    check_examples()
    check_free_groups()
    check_factors_embed()
    check_false_statements()
    check_quotients()
    check_exercises()
    print("all checks passed")
