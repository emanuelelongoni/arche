"""Checks of the concrete claims in 12-ping-pong.md.

Run from the cluster directory: python3 checks/ping_pong.py
Plain Python; no third-party package is needed.

Conventions, as in the lesson:
- A 2 x 2 matrix (p q; r s) is the tuple (p, q, r, s); entries are integers or Fractions.
  Matrices act on column vectors (x, y).
- A word in two symbols is a tuple of non-zero integers: 1, -1 for the first symbol and
  its inverse, 2, -2 for the second.  It is reduced if no two neighbours add to zero.
- A sequence in a free product of cyclic groups is a tuple of letters (i, x): x is a
  non-zero exponent of the generator of the factor with index i, taken modulo the order
  of that factor (order 0 means the factor is infinite cyclic).
- The script proves no general statement.  A claim about an infinite set of words is
  tested on all words up to a stated length; the Check record and the doubts file say
  which claims are tested in that way only.
"""
from fractions import Fraction as Fr
from itertools import product


def done(unit, note=""):
    print("ok", unit + (" " + note if note else ""))


# ---------------------------------------------------------------------------
# 2 x 2 matrices

I2 = (1, 0, 0, 1)
NEG = (-1, 0, 0, -1)


def mm(M, N):
    return (M[0] * N[0] + M[1] * N[2], M[0] * N[1] + M[1] * N[3],
            M[2] * N[0] + M[3] * N[2], M[2] * N[1] + M[3] * N[3])


def det(M):
    return M[0] * M[3] - M[1] * M[2]


def inv(M):
    d = det(M)
    assert d == 1
    return (M[3], -M[1], -M[2], M[0])


def mpow(M, n):
    R, X = I2, (M if n >= 0 else inv(M))
    for _ in range(abs(n)):
        R = mm(R, X)
    return R


def neg(M):
    return tuple(-x for x in M)


def ap(M, v):
    return (M[0] * v[0] + M[1] * v[1], M[2] * v[0] + M[3] * v[1])


def order(M, bound=24):
    R = I2
    for n in range(1, bound + 1):
        R = mm(R, M)
        if R == I2:
            return n
    return None


def up(m):
    return (1, m, 0, 1)


def low(m):
    return (1, 0, m, 1)


T, L = up(1), low(1)
S, U = (0, -1, 1, 0), (0, -1, 1, 1)


# ---------------------------------------------------------------------------
# words in two symbols

def reduced_words(length, letters=(1, -1, 2, -2)):
    """All reduced words of exactly the given length."""
    words = [()]
    for _ in range(length):
        words = [w + (y,) for w in words for y in letters if not w or w[-1] != -y]
    return words


def reduce_word(w):
    out = []
    for y in w:
        if out and out[-1] == -y:
            out.pop()
        else:
            out.append(y)
    return tuple(out)


def winv(w):
    return tuple(-y for y in reversed(w))


def wmul(*ws):
    out = ()
    for w in ws:
        out = reduce_word(out + w)
    return out


def wpow(w, n):
    return wmul(*([w if n > 0 else winv(w)] * abs(n)))


def value(w, gens, one, mul, inverse):
    """Value of a word: gens[0] for symbol 1, gens[1] for symbol 2, and so on."""
    R = one
    for y in w:
        g = gens[abs(y) - 1]
        R = mul(R, g if y > 0 else inverse(g))
    return R


def mvalue(w, gens):
    return value(w, gens, I2, mm, inv)


# ---------------------------------------------------------------------------
# free products of cyclic groups

class FreeProductOfCyclics:
    def __init__(self, orders):
        self.orders = orders

    def norm(self, i, x):
        n = self.orders[i]
        return x % n if n else x

    def reduce(self, seq):
        out = []
        for (i, x) in seq:
            x = self.norm(i, x)
            if x == 0:
                continue
            if out and out[-1][0] == i:
                y = self.norm(i, out[-1][1] + x)
                out.pop()
                if y != 0:
                    out.append((i, y))
            else:
                out.append((i, x))
        # a merge can produce no new neighbours of equal index: the stack keeps them apart
        return tuple(out)

    def mul(self, *seqs):
        out = ()
        for s in seqs:
            out = self.reduce(out + s)
        return out

    def inv(self, seq):
        return tuple((i, self.norm(i, -x)) for (i, x) in reversed(seq))

    def value(self, w, gens):
        return value(w, gens, (), self.mul, self.inv)


# ---------------------------------------------------------------------------
# the pair, and the theorem on the two shears

def in_A(v):
    return abs(v[0]) > abs(v[1])


def in_B(v):
    return abs(v[0]) < abs(v[1])


def check_pair_and_sanov():
    a, b = up(2), low(2)
    grid = [(Fr(x, 3), Fr(y, 3)) for x in range(-9, 10) for y in range(-9, 10)]
    # Case 1 of the pair: the regions are thrown into each other, for every non-zero power tried
    for v in grid:
        for n in list(range(-4, 0)) + list(range(1, 5)):
            if in_B(v):
                assert in_A(ap(mpow(a, n), v))
            if in_A(v):
                assert in_B(ap(mpow(b, n), v))
    assert ap(a, (0, 1)) == (2, 1) and ap(inv(b), (2, 1)) == (2, -3)
    # Case 2 of the pair: with 1 in place of 2 the regions are not thrown across
    assert in_B((-1, 2)) and ap(T, (-1, 2)) == (1, 2) and in_B((1, 2))
    assert in_A((2, -1)) and ap(L, (2, -1)) == (2, 1) and in_A((2, 1))
    J = mm(mm(T, inv(L)), T)
    assert J == (0, 1, -1, 0) and mm(J, J) == NEG and order(J) == 4
    done("grp.free.pair-shears-by-two-and-by-one")

    # the theorem for several values of m: no reduced word of length 1..7 has value I,
    # and the inclusions hold on the grid
    for m in [2, -2, Fr(5, 2), 3, Fr(-7, 2), 10]:
        a, b = up(m), low(m)
        for n in list(range(-3, 0)) + list(range(1, 4)):
            assert mpow(a, n) == up(n * m) and mpow(b, n) == low(n * m)
            for v in grid:
                if in_B(v):
                    assert in_A(ap(mpow(a, n), v))
                if in_A(v):
                    assert in_B(ap(mpow(b, n), v))
        seen = {}
        for k in range(1, 8):
            for w in reduced_words(k):
                M = mvalue(w, (a, b))
                assert M != I2
                assert M not in seen      # different reduced words, different matrices
                seen[M] = w
    done("grp.free.sanov-subgroup", "m = 2, -2, 5/2, 3, -7/2, 10; words up to length 7")
    done("grp.free.sanov-subgroup.proof-two-regions-of-the-plane")

    # the game by hand
    a, b = up(2), low(2)
    p = (0, 1)
    track = []
    for s in [a, inv(b), mpow(a, 2)]:
        p = ap(s, p)
        track.append(p)
    assert track == [(2, 1), (2, -3), (-10, -3)]
    assert [in_A(track[0]), in_B(track[1]), in_A(track[2])] == [True] * 3
    w = (1, 1, -2, 1)
    assert ap(mvalue(w, (a, b)), (0, 1)) == (-10, -3)
    # the commutator, conjugated by a
    c = (1, 2, -1, -2)
    conj = wmul((1,), c, (-1,))
    assert conj == (1, 1, 2, -1, -2, -1)
    p = (0, 1)
    track = []
    for s in [inv(a), inv(b), inv(a), b, mpow(a, 2)]:
        p = ap(s, p)
        track.append(p)
    assert track == [(-2, 1), (-2, 5), (-12, 5), (-12, -19), (-88, -19)]
    assert [in_A(track[0]), in_B(track[1]), in_A(track[2]), in_B(track[3]), in_A(track[4])] == [True] * 5
    assert mvalue(c, (a, b)) != I2 and mvalue(c, (a, b)) == (21, -8, 8, -3)
    done("grp.free.eg-the-game-played-by-hand")

    # the three matrices a, b, ab
    ab = mm(a, b)
    assert ab == (5, 2, 2, 1)
    assert mm(mm(a, b), inv(ab)) == I2
    for gens in [(a, ab), (b, ab), (a, b)]:
        for k in range(1, 8):
            for w in reduced_words(k):
                assert mvalue(w, gens) != I2
    # the substitution a -> a, b -> ab and its inverse a -> a, b -> a^-1 b
    for w in [x for k in range(0, 6) for x in reduced_words(k)]:
        phi = wmul(*[{1: (1,), -1: (-1,), 2: (1, 2), -2: (-2, -1)}[y] for y in w])
        psi = wmul(*[{1: (1,), -1: (-1,), 2: (-1, 2), -2: (-2, 1)}[y] for y in phi])
        assert psi == w
    done("grp.free.eg-three-matrices-and-their-product")


# ---------------------------------------------------------------------------
# SL_2(Z), the action on irrational numbers and PSL_2(Z)

def euclid_ST(M):
    """Return a list of (letter, exponent) with M = product, letters 'S' and 'T'."""
    word = []
    while M[2] != 0:
        p, r = M[0], M[2]
        rem = p % abs(r)
        q = (p - rem) // r
        M = mm(mpow(T, -q), M)
        assert M[0] == rem and 0 <= rem < abs(r)
        word.append(('T', q))
        M = mm(S, M)
        assert abs(M[2]) == rem
        word.append(('S', -1))
    assert M[0] == M[3] and M[0] in (1, -1)
    word.append(('T', M[1] * M[0]))
    if M[0] == -1:
        word.append(('S', 2))
    return word


def value_ST(word):
    R = I2
    for (l, k) in word:
        R = mm(R, mpow(T if l == 'T' else S, k))
    return R


C2C3 = FreeProductOfCyclics([2, 3])     # factor 0 = <s>, factor 1 = <u>
s_, u_ = ((0, 1),), ((1, 1),)


def psl_normal_form(M):
    """Reduced sequence in C_2 * C_3 whose value is M up to sign."""
    seq = ()
    for (l, k) in euclid_ST(M):
        if l == 'S':
            piece = [s_] * (k % 2)
        elif k >= 0:
            piece = [s_, u_] * k                     # T = SU up to sign
        else:
            piece = [C2C3.inv(u_), s_] * (-k)        # T^-1 = U^-1 S up to sign
        seq = C2C3.mul(seq, *piece)
    return seq


def seq_matrix(seq):
    R = I2
    for (i, x) in seq:
        R = mm(R, S if i == 0 else mpow(U, x))
    return R


def reduced_sequences_c2c3(length):
    seqs = [()]
    for _ in range(length):
        new = []
        for q in seqs:
            for letter in [(0, 1), (1, 1), (1, 2)]:
                if not q or q[-1][0] != letter[0]:
                    new.append(q + (letter,))
        seqs = new
    return seqs


def mobius(M, z):
    return (M[0] * z + M[1]) / (M[2] * z + M[3])


def check_sl2z():
    assert mm(S, S) == NEG and order(S) == 4
    assert mm(U, U) == (-1, -1, 1, 0) and mpow(U, 3) == NEG and order(U) == 6
    assert mm(S, U) == neg(T) and mm(inv(S), U) == T
    assert mm(S, mm(U, U)) == neg(L) and mm(inv(S), mm(U, U)) == L
    assert mm(U, S) == neg(inv(L))
    # generation: the algorithm of the proof on every matrix of determinant 1 with small entries
    R = range(-7, 8)
    count = 0
    for p, q, r, s in product(R, R, R, R):
        if p * s - q * r == 1:
            M = (p, q, r, s)
            assert value_ST(euclid_ST(M)) == M
            nf = psl_normal_form(M)
            assert seq_matrix(nf) in (M, neg(M))
            count += 1
    assert count > 500
    done("grp.free.psl2z-is-free-product", "generation tested on %d matrices" % count)

    # the Moebius maps: formulas, composition, and the two inclusions, on rational test points
    pts = [Fr(p, q) for p in range(-30, 31) for q in range(1, 8)]
    mats = [S, U, mm(U, U), T, L, (7, 5, 4, 3), (2, -5, 1, -2)]
    for z in pts:
        if z != 0:
            assert mobius(S, z) == -1 / z and mobius(neg(S), z) == -1 / z
            assert mobius(mm(U, U), z) == -1 - 1 / z
        if z != -1:
            assert mobius(U, z) == -1 / (z + 1)
        if z > 0:
            assert -1 < mobius(U, z) < 0 and mobius(mm(U, U), z) < -1 and mobius(S, z) < 0
        if z < 0:
            assert mobius(S, z) > 0
        for M in mats:
            for N in mats:
                if N[2] * z + N[3] != 0:
                    y = mobius(N, z)
                    if M[2] * y + M[3] != 0:
                        assert mobius(mm(M, N), z) == mobius(M, y)
    # the powers of U do NOT throw negative numbers to positive ones: U(-1/2) = -2
    assert mobius(U, Fr(-1, 2)) == -2
    done("grp.free.mobius-action-on-irrationals", "formulas and composition on rational points")

    # no non-empty reduced sequence of length <= 12 has value +-I; values differ up to sign
    seen = set()
    total = 0
    for k in range(0, 13):
        for q in reduced_sequences_c2c3(k):
            M = seq_matrix(q)
            key = max(M, neg(M))
            assert key not in seen
            seen.add(key)
            if k > 0:
                assert M not in (I2, NEG)
            total += 1
    done("grp.free.psl2z-is-free-product.proof-positive-and-negative-numbers",
         "%d reduced sequences of length <= 12 have different values up to sign" % total)

    # Proof B: products of T and L are non-negative with entry sum >= 3; the six matrices
    for k in range(1, 11):
        for w in product((T, L), repeat=k):
            P = I2
            for X in w:
                P = mm(P, X)
            assert min(P) >= 0 and sum(P) >= 3
    for X in [S, U, mm(U, U), inv(T), inv(L)]:
        assert min(X) < 0 < max(X)
    assert mm(inv(U), inv(S)) == neg(inv(T)) or mm(inv(U), inv(S)) == inv(T)
    assert mm(mpow(U, -2), inv(S)) in (inv(L), neg(inv(L)))
    done("grp.free.psl2z-is-free-product.proof-products-of-two-positive-matrices")

    # the worked example
    M = (7, 5, 4, 3)
    assert det(M) == 1
    assert mm(inv(T), M) == (3, 2, 4, 3) and mm(inv(L), (3, 2, 4, 3)) == (3, 2, 1, 1)
    assert mm(mpow(T, -2), (3, 2, 1, 1)) == L
    assert mm(mm(T, L), mm(mpow(T, 2), L)) == M
    nf = psl_normal_form(M)
    expected = ((0, 1), (1, 1), (0, 1), (1, 2), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 2))
    assert nf == expected and seq_matrix(expected) in (M, neg(M))
    assert seq_matrix(expected) == neg(M)     # five factors, each equal to -T or -L
    done("grp.free.eg-a-matrix-as-a-word-in-the-two-generators")


# ---------------------------------------------------------------------------
# free subgroups of free products; conjugates in F(a, b)

def check_free_product_commutators():
    P = C2C3
    a = ((0, 1),)                    # the element of order 2 (plays h)
    b, b2 = ((1, 1),), ((1, 2),)     # g_1 = b, g_2 = b^2
    u = P.mul(b, a, P.inv(b), P.inv(a))
    v = P.mul(b2, a, P.inv(b2), P.inv(a))
    assert u == ((1, 1), (0, 1), (1, 2), (0, 1)) and v == ((1, 2), (0, 1), (1, 1), (0, 1))
    assert P.inv(u) == ((0, 1), (1, 1), (0, 1), (1, 2)) and P.inv(v) == ((0, 1), (1, 2), (0, 1), (1, 1))
    # the junctions listed in the example
    assert P.mul(u, P.inv(v)) == ((1, 1), (0, 1), (1, 1), (0, 1), (1, 1))
    assert P.mul(P.inv(u), v) == ((0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1))
    assert P.mul(v, P.inv(u), v) == ((1, 2), (0, 1), (1, 2), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1))
    gens = (u, v)
    for k in range(1, 9):
        for w in reduced_words(k):
            val = P.value(w, gens)
            # at least one term of the factor <a> for each of the k factors
            assert sum(1 for (i, x) in val if i == 0) >= k
            # the invariant of the proof: the last two terms are those of the last factor
            last = gens[abs(w[-1]) - 1] if w[-1] > 0 else P.inv(gens[abs(w[-1]) - 1])
            assert val[-2:] == last[-2:]
    done("grp.free.free-product-contains-free-group", "C2 * C3, words up to length 8")
    done("grp.free.eg-a-free-subgroup-of-c2-c3")
    # other instances: C3 * C3 (g = generator of the first factor), Z * C2, C4 * C2
    for orders, g1, g2, h in [([3, 3], 1, 2, 1), ([0, 2], 1, 2, 1), ([0, 2], 1, -1, 1),
                              ([4, 2], 1, 3, 1), ([4, 2], 1, 2, 1), ([3, 0], 1, 2, 5)]:
        Q = FreeProductOfCyclics(orders)
        G1, G2, H = ((0, g1),), ((0, g2),), ((1, h),)
        uu = Q.mul(G1, H, Q.inv(G1), Q.inv(H))
        vv = Q.mul(G2, H, Q.inv(G2), Q.inv(H))
        for k in range(1, 8):
            for w in reduced_words(k):
                val = Q.value(w, (uu, vv))
                assert sum(1 for (i, x) in val if i == 1) >= k
    done("grp.free.free-product-contains-free-group.proof-a-syllable-of-each-factor-survives",
         "five more instances, words up to length 7")


def conj(n):
    """b^n a b^-n as a reduced word."""
    bn = (2,) * n if n >= 0 else (-2,) * (-n)
    return bn + (1,) + winv(bn)


def check_conjugates():
    idx = [-2, -1, 0, 1, 2]
    cs = [conj(n) for n in idx]
    letters = tuple(range(1, 6)) + tuple(-i for i in range(1, 6))
    for k in range(1, 5):
        for w in reduced_words(k, letters):
            val = value(w, cs, (), lambda x, y: reduce_word(x + y), winv)
            assert val != ()
            # Proof B: collect runs c_{n_1}^{k_1} ... and compare with the predicted word
            runs = []
            for y in w:
                n = idx[abs(y) - 1]
                e = 1 if y > 0 else -1
                if runs and runs[-1][0] == n:
                    runs[-1][1] += e
                else:
                    runs.append([n, e])
            pred = ()
            prev = 0
            for (n, e) in runs:
                d = n - prev
                pred += ((2,) * d if d >= 0 else (-2,) * (-d)) + ((1,) * e if e > 0 else (-1,) * (-e))
                prev = n
            pred += (2,) * (-prev) if prev <= 0 else (-2,) * prev
            assert pred == val and reduce_word(pred) == pred
    # Proof A: a non-zero power of c_n throws X_m into X_n for m != n
    def X(n, w):
        bn = (2,) * n if n >= 0 else (-2,) * (-n)
        return len(w) > len(bn) and w[:len(bn)] == bn and abs(w[len(bn)]) == 1
    words = [w for k in range(0, 7) for w in reduced_words(k)]
    for w in words:
        assert sum(1 for n in range(-7, 8) if X(n, w)) <= 1       # the sets are disjoint
        for m in idx:
            if X(m, w):
                for n in idx:
                    if n != m:
                        for e in (-3, -2, -1, 1, 2, 3):
                            assert X(n, wmul(wpow(conj(n), e), w))
    done("grp.free.conjugates-free-of-infinite-rank", "n = -2..2, words up to length 4")
    done("grp.free.conjugates-free-of-infinite-rank.proof-ping-pong-on-reduced-words")
    done("grp.free.conjugates-free-of-infinite-rank.proof-read-off-the-reduced-form")
    # the example: n = 0, 1, 2
    c0, c1, c2 = conj(0), conj(1), conj(2)
    assert c1 == (2, 1, -2) and c2 == (2, 2, 1, -2, -2)
    assert wmul(c2, winv(c1), c0, c0, c1) == (2, 2, 1, -2, -1, -2, 1, 1, 2, 1, -2)
    for k in range(1, 7):
        for w in reduced_words(k, (1, -1, 2, -2, 3, -3)):
            assert value(w, [c0, c1, c2], (), lambda x, y: reduce_word(x + y), winv) != ()
    done("grp.free.eg-three-conjugates-of-rank-three")
    # every free basis plays ping-pong on the reduced words
    for w in words:
        if w and abs(w[0]) == 2:
            for e in (-3, -2, -1, 1, 2, 3):
                assert abs(wmul(wpow((1,), e), w)[0]) == 1
        if w and abs(w[0]) == 1:
            for e in (-3, -2, -1, 1, 2, 3):
                assert abs(wmul(wpow((2,), e), w)[0]) == 2
        # the form with attracting and repelling sets: D(y) = words beginning with y
        for y in (1, -1, 2, -2):
            if not (w and w[0] == -y):
                assert wmul((y,), w)[0] == y
    done("grp.free.eg-every-free-basis-plays-ping-pong")


# ---------------------------------------------------------------------------
# rotations

class Q2:
    """Numbers p + q sqrt(2) with rational p, q."""

    def __init__(self, p, q=0):
        self.p, self.q = Fr(p), Fr(q)

    def __add__(self, o):
        return Q2(self.p + o.p, self.q + o.q)

    def __mul__(self, o):
        return Q2(self.p * o.p + 2 * self.q * o.q, self.p * o.q + self.q * o.p)

    def __eq__(self, o):
        return self.p == o.p and self.q == o.q


def m3mul(M, N, mul=lambda x, y: x * y, add=lambda x, y: x + y):
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            t = mul(M[i][0], N[0][j])
            for k in (1, 2):
                t = add(t, mul(M[i][k], N[k][j]))
            row.append(t)
        out.append(tuple(row))
    return tuple(out)


def transpose(M):
    return tuple(tuple(M[j][i] for j in range(3)) for i in range(3))


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def MA(e):          # 3 D^-1 A^e D
    return ((1, -4 * e, 0), (2 * e, 1, 0), (0, 0, 3))


def MB(e):          # 3 D^-1 B^e D
    return ((3, 0, 0), (0, 1, -2 * e), (0, 4 * e, 1))


def check_rotations():
    # the real matrices: entries in Q(sqrt 2); orthogonal, determinant 1, cos = 1/3
    r = Q2(0, Fr(2, 3))                        # 2 sqrt(2) / 3
    mr = Q2(0, Fr(-2, 3))
    third, one, zero = Q2(Fr(1, 3)), Q2(1), Q2(0)
    A = ((third, mr, zero), (r, third, zero), (zero, zero, one))
    Ainv = ((third, r, zero), (mr, third, zero), (zero, zero, one))
    B = ((one, zero, zero), (zero, third, mr), (zero, r, third))
    Binv = ((one, zero, zero), (zero, third, r), (zero, mr, third))
    Q2I = tuple(tuple(Q2(x) for x in row) for row in I3)
    for X, Y in [(A, Ainv), (B, Binv)]:
        assert m3mul(X, Y) == Q2I and transpose(X) == Y
    assert r * r == Q2(Fr(8, 9)) and third * third + r * r == one       # cos^2 + sin^2 = 1
    # A^e = (1/3) D M_A(e) D^-1 with D = diag(1, sqrt 2, 1)
    D = ((one, zero, zero), (zero, Q2(0, 1), zero), (zero, zero, one))
    Dinv = ((one, zero, zero), (zero, Q2(0, Fr(1, 2)), zero), (zero, zero, one))
    for X, M in [(A, MA(1)), (Ainv, MA(-1)), (B, MB(1)), (Binv, MB(-1))]:
        MQ = tuple(tuple(Q2(Fr(x, 3)) for x in row) for row in M)
        assert m3mul(m3mul(D, MQ), Dinv) == X
        assert det3(M) == 27          # so det X = 1
    # integer matrices modulo 3 are c c^T
    cvec = {1: (1, -1, 0), -1: (1, 1, 0), 2: (0, 1, 1), -2: (0, 1, -1)}
    Mint = {1: MA(1), -1: MA(-1), 2: MB(1), -2: MB(-1)}
    for y, c in cvec.items():
        for i in range(3):
            for j in range(3):
                assert (Mint[y][i][j] - c[i] * c[j]) % 3 == 0
    for y in cvec:
        for z in cvec:
            dot = sum(p * q for p, q in zip(cvec[y], cvec[z])) % 3
            assert (dot == 0) == (z == -y)
    assert m3mul(MA(1), MA(-1)) == tuple(tuple(9 * x for x in row) for row in I3)
    # every reduced word of length 1..8: the product of the integer matrices is not 0 mod 3
    total = 0
    for k in range(1, 9):
        for w in reduced_words(k):
            Pm = I3
            for y in w:
                Pm = m3mul(Pm, Mint[y])
            assert any(x % 3 for row in Pm for x in row)
            assert Pm != tuple(tuple(3 ** k * x for x in row) for row in I3)
            # the middle coordinate of the first column: not divisible by 3 iff the last letter is A^+-1
            assert (Pm[1][0] % 3 != 0) == (abs(w[-1]) == 1)
            total += 1
    done("grp.free.free-subgroup-of-so3", "%d reduced words of length <= 8" % total)
    done("grp.free.free-subgroup-of-so3.proof-reduce-mod-3")
    # non-example: two rotations about the same axis commute
    A2 = m3mul(A, A)
    assert m3mul(A, A2) == m3mul(A2, A)

    # Exercise 17: the angle arccos(3/5), modulo 5
    def NA(e):
        return ((3, -4 * e, 0), (4 * e, 3, 0), (0, 0, 5))

    def NB(e):
        return ((5, 0, 0), (0, 3, -4 * e), (0, 4 * e, 3))
    for e in (1, -1):
        for N in (NA(e), NB(e)):
            assert m3mul(N, transpose(N)) == tuple(tuple(25 * x for x in row) for row in I3)
            assert det3(N) == 125
    c5 = {1: (3, -1, 0), -1: (3, 1, 0), 2: (0, 3, -1), -2: (0, 3, 1)}       # columns
    r5 = {1: (1, 2, 0), -1: (1, -2, 0), 2: (0, 1, 2), -2: (0, 1, -2)}       # rows
    N5 = {1: NA(1), -1: NA(-1), 2: NB(1), -2: NB(-1)}
    for y in c5:
        for i in range(3):
            for j in range(3):
                assert (N5[y][i][j] - c5[y][i] * r5[y][j]) % 5 == 0
    for y in c5:
        for z in c5:
            dot = sum(p * q for p, q in zip(r5[y], c5[z])) % 5
            assert (dot == 0) == (z == -y)
    for k in range(1, 8):
        for w in reduced_words(k):
            Pm = I3
            for y in w:
                Pm = m3mul(Pm, N5[y])
            assert any(x % 5 for row in Pm for x in row)
    done("x.grp.free.ping-pong.17")


# ---------------------------------------------------------------------------
# false statements and non-examples

def aff_mul(f, g):          # maps x -> f[0] x + f[1]; (f g)(x) = f(g(x))
    return (f[0] * g[0], f[0] * g[1] + f[1])


def aff_inv(f):
    return (1 / f[0], -f[1] / f[0])


def check_false_statements():
    J = mm(mm(T, inv(L)), T)
    assert J == (0, 1, -1, 0) and order(J) == 4
    rel = wpow((1, -2, 1), 4)
    assert rel == (1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1) and mvalue(rel, (T, L)) == I2
    assert order(mm(T, inv(L))) == 6
    assert mm(S, inv(J)) == I2 or J == inv(S)
    done("grp.free.false-unipotent-pair-is-free")

    # two groups of order two
    swap = {1: 2, 2: 1}
    assert {swap[x] for x in {2}} == {1} and {swap[x] for x in {1}} == {2}
    assert {swap[swap[x]] for x in (1, 2)} == {1, 2} and all(swap[swap[x]] == x for x in (1, 2))
    s = {1: 2, 2: 1, 3: 4, 4: 3}
    t = {1: 4, 4: 1, 2: 3, 3: 2}
    A, B = {1, 3}, {2, 4}
    assert {s[x] for x in B} == A and {t[x] for x in A} == B
    st = {x: s[t[x]] for x in s}
    ts = {x: t[s[x]] for x in s}
    assert st == ts and all(st[st[x]] == x for x in s) and s != t
    done("grp.free.false-ping-pong-with-two-groups-of-order-two")

    # x -> 2x and x -> 2x + 1
    a, b = (Fr(2), Fr(0)), (Fr(2), Fr(1))
    Y = range(-50, 51)
    ia = {a[0] * y + a[1] for y in Y}
    ib = {b[0] * y + b[1] for y in Y}
    assert not (ia & ib) and all(x.denominator == 1 for x in ia | ib)
    t = aff_mul(b, aff_inv(a))
    assert t == (1, 1)
    w = (1, 2, -1, -2, 1, -2)
    assert reduce_word(w) == w
    assert value(w, (a, b), (Fr(1), Fr(0)), aff_mul, aff_inv) == (1, 0)
    # positive words of length <= 8 have different values
    seen = set()
    for k in range(0, 9):
        for pw in product((1, 2), repeat=k):
            val = value(pw, (a, b), (Fr(1), Fr(0)), aff_mul, aff_inv)
            assert val not in seen
            seen.add(val)
    done("grp.free.false-positive-ping-pong-gives-a-free-group")

    # C2 * C2: squares of any two elements commute (ball of radius 7)
    P = FreeProductOfCyclics([2, 2])
    ball = [()]
    for k in range(1, 8):
        ball += [tuple((j % 2, 1) for j in range(start, start + k)) for start in (0, 1)]
    for x in ball:
        for y in ball:
            xx, yy = P.mul(x, x), P.mul(y, y)
            assert P.mul(xx, yy) == P.mul(yy, xx)
    assert wmul((1, 1), (2, 2)) != wmul((2, 2), (1, 1))
    done("grp.free.false-every-free-product-contains-a-free-group-of-rank-2")

    # S and U: the hypotheses hold for the generators and their inverses only
    assert order(S) == 4 and order(U) == 6 and mm(S, S) == NEG and mpow(U, 3) == NEG
    for z in [Fr(p, q) for p in range(1, 40) for q in range(1, 9)]:
        assert mobius(U, z) < 0 and mobius(inv(U), z) < 0 and mobius(S, -z) > 0
    done("grp.free.false-ping-pong-checked-on-generators-only")
    done("grp.free.eg-three-non-examples")


# ---------------------------------------------------------------------------
# exercises

def check_exercises():
    a, b = up(2), low(2)
    # Exercise 1
    p = (1, 0)
    track = []
    for s in [mpow(b, 2), inv(a), b]:
        p = ap(s, p)
        track.append(p)
    assert track == [(1, 4), (-7, 4), (-7, -10)]
    assert [in_B(track[0]), in_A(track[1]), in_B(track[2])] == [True] * 3
    assert mvalue((2, -1, 2, 2), (a, b)) == (-7, -2, -10, -3)
    done("x.grp.free.ping-pong.01")
    # Exercise 2
    assert mvalue(wpow((1, -2, 1), 4), (T, L)) == I2
    assert mvalue(wpow((1, -2), 6), (T, L)) == I2 and mpow(mm(T, inv(L)), 3) == NEG
    rels = {k: [w for w in reduced_words(k) if mvalue(w, (T, L)) == I2] for k in range(1, 8)}
    assert all(not rels[k] for k in range(1, 6)) and not rels[7]
    assert (1, -2, 1, 2, -1, 2) in rels[6] and len(rels[6]) == 12
    assert mm(mm(T, inv(L)), T) == mm(mm(inv(L), T), inv(L))        # the braid relation
    done("x.grp.free.ping-pong.02", "the shortest non-empty reduced words in T, L with value I have 6 letters")
    # Exercise 3: homomorphisms from a free group of rank 2 to S_3 and to C_2
    assert 6 ** 2 == 36 and 2 ** 2 - 1 == 3
    done("x.grp.free.ping-pong.03")
    # Exercise 4
    assert mpow(T, 2) == a and mpow(L, 2) == b
    assert mm(T, L) != mm(L, T) and order(T) is None and order(L) is None
    x, y = up(3), low(3)
    for k in range(1, 7):
        for w in reduced_words(k):
            assert mvalue(w, (x, y)) != I2
    done("x.grp.free.ping-pong.04")
    # Exercise 5
    M1, M2 = (3, 5, 1, 2), (2, -5, 1, -2)
    assert det(M1) == 1 and det(M2) == 1
    assert mm(mm(T, T), mm(L, T)) == M1
    nf1 = psl_normal_form(M1)
    assert nf1 == ((0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 2), (0, 1), (1, 1))
    nf2 = psl_normal_form(M2)
    assert nf2 == ((0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 2), (0, 1), (1, 2), (0, 1))
    assert seq_matrix(nf2) in (M2, neg(M2))
    assert order(M2) == 4 and mm(M2, M2) == NEG
    g = mm(T, T)
    assert mm(mm(g, S), inv(g)) == M2
    conj_form = C2C3.mul(s_, u_, s_, u_, s_, C2C3.inv(u_), s_, C2C3.inv(u_), s_)
    assert conj_form == nf2
    done("x.grp.free.ping-pong.05")
    # Exercise 7: z -> -1/z and z -> z + lam, lam >= 2; and lam = 1
    P = FreeProductOfCyclics([2, 0])
    letters = [(0, 1)] + [(1, n) for n in (-2, -1, 1, 2)]
    for lam in [2, Fr(5, 2), 3]:
        seqs = [()]
        for k in range(1, 8):
            seqs = [q + (l,) for q in seqs for l in letters if not q or q[-1][0] != l[0]]
            for q in seqs:
                M = I2
                for (i, n) in q:
                    M = mm(M, S if i == 0 else up(n * lam))
                assert M not in (I2, NEG)
        for z in [Fr(p, 7) for p in range(-6, 7)]:
            for n in (-3, -2, -1, 1, 2, 3):
                assert abs(z + n * lam) > 1
            if z != 0:
                assert abs(-1 / (z + 5)) < 1
    assert mpow(mm(S, T), 3) == I2 or mpow(mm(S, T), 3) == NEG
    done("x.grp.free.ping-pong.07")
    # Exercise 8
    assert in_B((-1, 2)) and not in_A(ap(T, (-1, 2)))
    assert abs(-1 + 2) < abs(2)
    done("x.grp.free.ping-pong.08")
    # Exercise 10: a and b fixing a common point; A = B = {p}
    r1, r2 = (0, -1, 1, 0), (-1, 0, 0, -1)
    assert ap(r1, (0, 0)) == (0, 0) and mm(r1, r2) == mm(r2, r1)
    done("x.grp.free.ping-pong.10")
    # Exercise 11: x and c x c in Z * C2
    P = FreeProductOfCyclics([0, 2])
    x, c = ((0, 1),), ((1, 1),)
    y = P.mul(c, x, c)
    for k in range(1, 9):
        for w in reduced_words(k):
            assert P.value(w, (x, y)) != ()
    assert P.mul(x, x, y, P.inv(x)) == ((0, 2), (1, 1), (0, 1), (1, 1), (0, -1))
    done("x.grp.free.ping-pong.11")
    # Exercise 12: a^n b^n, n = 1..4
    ws = [(1,) * n + (2,) * n for n in range(1, 5)]
    letters = tuple(range(1, 5)) + tuple(-i for i in range(1, 5))
    for k in range(1, 6):
        for w in reduced_words(k, letters):
            val = value(w, ws, (), lambda p, q: reduce_word(p + q), winv)
            assert val != ()
    assert wmul(ws[2], winv(ws[0]), ws[1]) == (1, 1, 1, 2, 2, 1, 2, 2)
    done("x.grp.free.ping-pong.12", "n = 1..4, words up to length 5")
    # Exercises 13 and 14: finite orders in SL_2(Z); the centre
    R = range(-6, 7)
    orders = set()
    for p, q, r, s in product(R, R, R, R):
        if p * s - q * r == 1:
            M = (p, q, r, s)
            o = order(M, 12)
            tr = p + s
            if M in (I2, NEG):
                assert o in (1, 2)
            else:
                assert (o is not None) == (abs(tr) <= 1)
                if o is not None:
                    assert o == {0: 4, 1: 6, -1: 3}[tr]
            if o is not None:
                orders.add(o)
            if o == 2:
                assert M == NEG
    assert orders == {1, 2, 3, 4, 6}
    assert order(neg(U)) == 3 and order(U) == 6 and order(S) == 4
    for X in (S, U, T, L):
        assert mm(NEG, X) == mm(X, NEG)
    done("x.grp.free.ping-pong.13")
    done("x.grp.free.ping-pong.14")
    # Exercises 15 and 16: the subgroup generated by a and b
    def in_gamma(M):
        return (det(M) == 1 and M[0] % 4 == 1 and M[3] % 4 == 1
                and M[1] % 2 == 0 and M[2] % 2 == 0)

    def descend(M):
        """Write M in Gamma as a product of powers of a and b, by the argument of the solution."""
        word = []
        while M[2] != 0:
            p, r = M[0], M[2]
            if abs(p) > abs(r):
                k = -((p + abs(r)) // (2 * r)) if r > 0 else ((p + abs(r)) // (2 * abs(r)))
                # choose k with |p + 2 k r| < |r|
                k = next(j for j in range(-abs(p) - 2, abs(p) + 3) if abs(p + 2 * j * r) < abs(r))
                M = mm(mpow(a, k), M)
                word.append((1, -k))
            else:
                k = next(j for j in range(-abs(r) - 2, abs(r) + 3) if abs(r + 2 * j * p) < abs(p))
                M = mm(mpow(b, k), M)
                word.append((2, -k))
            assert in_gamma(M)
        assert M[0] == 1 and M[3] == 1 and M[1] % 2 == 0
        word.append((1, M[1] // 2))
        return word
    R = range(-13, 14)
    n_gamma = 0
    for p, q, r, s in product(R, R, R, R):
        if p * s - q * r == 1 and in_gamma((p, q, r, s)):
            M = (p, q, r, s)
            P_ = I2
            for (g, k) in descend(M):
                P_ = mm(P_, mpow(a if g == 1 else b, k))
            assert P_ == M
            n_gamma += 1
    for k in range(0, 8):
        for w in reduced_words(k):
            assert in_gamma(mvalue(w, (a, b)))
    assert in_gamma(I2) and not in_gamma(NEG) and not in_gamma(T) and not in_gamma(S)
    # the index: reduce modulo 4
    def mod4(M):
        return tuple(x % 4 for x in M)
    G4 = {mod4(I2)}
    frontier = [mod4(I2)]
    while frontier:
        new = []
        for M in frontier:
            for X in (T, L):
                N = mod4(mm(M, X))
                if N not in G4:
                    G4.add(N)
                    new.append(N)
        frontier = new
    all4 = [M for M in product(range(4), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 4 == 1]
    assert len(G4) == 48 and len(all4) == 48
    H4 = [M for M in all4 if M[0] == 1 and M[3] == 1 and M[1] % 2 == 0 and M[2] % 2 == 0]
    assert len(H4) == 4 and 48 // len(H4) == 12
    G2 = {tuple(x % 2 for x in M) for M in G4}
    assert len(G2) == 6
    # modulo 2 the images of T and L have order 2 and do not commute
    T2, L2 = (1, 1, 0, 1), (1, 0, 1, 1)
    m2 = lambda M, N: tuple(x % 2 for x in mm(M, N))
    assert m2(T2, T2) == I2 and m2(L2, L2) == I2 and m2(T2, L2) != m2(L2, T2)
    done("x.grp.free.ping-pong.15", "descent tested on %d matrices; index 12 by reduction mod 4" % n_gamma)
    done("x.grp.free.ping-pong.16")
    # Exercise 18: traces and elements of finite order
    for m in [1, Fr(1, 2), Fr(1, 3), Fr(3, 2), 2, Fr(2, 3)]:
        for p in range(-4, 5):
            for q in range(-4, 5):
                M = mm(mpow(up(m), p), mpow(low(m), q))
                assert M[0] + M[3] == 2 + p * q * m * m
    assert order(mm(T, inv(L))) == 6 and order(mm(T, mpow(L, -2))) == 4 and order(mm(T, mpow(L, -3))) == 3
    h = Fr(1, 2)
    assert order(mm(mpow(up(h), 2), mpow(low(h), -2))) == 6
    assert order(mm(mpow(up(h), 4), mpow(low(h), -2))) == 4
    assert order(mm(mpow(up(h), 4), mpow(low(h), -3))) == 3
    for s in range(1, 8):
        m = Fr(1, s)
        assert order(mm(mpow(up(m), s), mpow(low(m), -s))) == 6
    for (r, s) in [(2, 3), (3, 2), (3, 4), (4, 3), (5, 3), (3, 5), (2, 5), (5, 4)]:
        # no p, q with p q r^2 = -j s^2 for j = 1, 2, 3 (so no element a^p b^q of finite order)
        for j in (1, 2, 3):
            assert (j * s * s) % (r * r) != 0
    # m = 3/2: a known relation is not found by this method; none is asserted here.
    # Part (d): the entries of a word are polynomials in m; one instance, by evaluation at many m
    w = (1, 2, -1, -2)
    for m in [Fr(k, 7) for k in range(1, 30)]:
        M = mvalue(w, (up(m), low(m)))
        assert M == (1 + m ** 2 + m ** 4, -m ** 3, m ** 3, 1 - m ** 2)
    done("x.grp.free.ping-pong.18")


def check_late():
    """Assertions added after the exercises were written; each names its unit."""
    # grp.free.eg-three-non-examples, item 1: T L and L T; item 2: two rotations about one axis commute
    assert mm(T, L) == (2, 1, 1, 1) and mm(L, T) == (1, 1, 1, 2)
    r, mr = Q2(0, Fr(2, 3)), Q2(0, Fr(-2, 3))
    third, one, zero = Q2(Fr(1, 3)), Q2(1), Q2(0)
    A = ((third, mr, zero), (r, third, zero), (zero, zero, one))
    A2 = m3mul(A, A)
    assert m3mul(A, A2) == m3mul(A2, A)
    # grp.free.psl2z-is-free-product.proof-products-of-two-positive-matrices: the six left-over matrices
    assert inv(S) == neg(S) and inv(U) == neg(mm(U, U)) and mpow(U, -2) == neg(U)
    assert mm(inv(U), inv(S)) == neg(inv(T)) and mm(mpow(U, -2), inv(S)) == neg(inv(L))
    assert mm(S, U) == neg(T) and mm(S, mm(U, U)) == neg(L)
    # x.grp.free.ping-pong.11: <x, c x c> is normal in Z * C2
    P = FreeProductOfCyclics([0, 2])
    x, c = ((0, 1),), ((1, 1),)
    y = P.mul(c, x, c)
    assert P.mul(c, y, c) == x and P.mul(c, c) == ()
    assert P.mul(x, y, P.inv(x)) == ((0, 1), (1, 1), (0, 1), (1, 1), (0, -1))
    assert P.mul(P.inv(x), y, x) == ((0, -1), (1, 1), (0, 1), (1, 1), (0, 1))
    # x.grp.free.ping-pong.13: (-U)^3 = I, -S = S^-1
    assert mpow(neg(U), 3) == I2 and neg(S) == inv(S)
    # x.grp.free.ping-pong.14: S^4 = U^6 = I and S^2 U^3 = I
    assert mpow(S, 4) == I2 and mpow(U, 6) == I2 and mm(mm(S, S), mpow(U, 3)) == I2
    # x.grp.free.ping-pong.15: the five elements modulo 2; chi(-I) = 3
    m2 = lambda M: tuple(v % 2 for v in M)
    assert len({m2(I2), m2(T), m2(L), m2(mm(T, L)), m2(mm(L, T))}) == 5
    assert NEG[0] % 4 == 3
    # x.grp.free.ping-pong.16: -I in Gamma(2); a = T^2 = (SU)^2 and b = L^2 = (SU^2)^2
    assert all(v % 2 == w for v, w in zip(NEG, (1, 0, 0, 1)))
    a2, b2 = up(2), low(2)
    assert mm(T, T) == a2 and mm(L, L) == b2
    assert mpow(mm(S, U), 2) == a2 and mpow(mm(S, mm(U, U)), 2) == b2
    # x.grp.free.ping-pong.18 (f): m0 = 3 - 2 sqrt 2; no reduced word of length <= 7 has value I,
    # and the conjugate 3 + 2 sqrt 2 is at least 2
    def q2mm(M, N):
        return (M[0] * N[0] + M[1] * N[2], M[0] * N[1] + M[1] * N[3],
                M[2] * N[0] + M[3] * N[2], M[2] * N[1] + M[3] * N[3])
    o, z = Q2(1), Q2(0)
    m0, n0 = Q2(3, -2), Q2(-3, 2)
    gens = {1: (o, m0, z, o), -1: (o, n0, z, o), 2: (o, z, m0, o), -2: (o, z, n0, o)}
    Iq = (o, z, z, o)
    for k in range(1, 8):
        for w in reduced_words(k):
            M = Iq
            for l in w:
                M = q2mm(M, gens[l])
            assert not all(M[i] == Iq[i] for i in range(4))
    assert (3 + 2 * 1.4142) > 2 and 0 < 3 - 2 * 1.4143 < 2 and Q2(3, -2) * Q2(3, 2) == Q2(1)
    print("ok  late assertions for eg-three-non-examples, Proof B of psl2z, exercises 11, 13, 14, 15, 16, 18")


if __name__ == "__main__":
    check_pair_and_sanov()
    check_sl2z()
    check_free_product_commutators()
    check_conjugates()
    check_rotations()
    check_false_statements()
    check_exercises()
    check_late()
    print("all checks passed")
