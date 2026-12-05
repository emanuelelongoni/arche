"""Checks of the concrete claims in 05-cyclic-reduction.md.

Run from the cluster directory: python3 checks/cyclic_reduction.py
Lines ending "(instances)" check instances of a general claim only; they do not earn the mark `script`.

Words are tuples of letters; a letter is a pair (symbol, sign) with sign +1 or -1.
An element of F(X) is its reduced word.
"""
from fractions import Fraction
from itertools import product


# --- words and the free group ----------------------------------------------------------

def W(text):
    """Parse 'a b A' (capital = formal inverse) or exponents like 'a^2 b^-1' into a word."""
    out = []
    for tok in text.split():
        if "^" in tok:
            base, exp = tok.split("^")
            n = int(exp)
        else:
            base, n = tok, 1
        if base.isupper():
            base, n = base.lower(), -n
        sign = 1 if n > 0 else -1
        out += [(base, sign)] * abs(n)
    return tuple(out)


def inv_letter(y):
    return (y[0], -y[1])


def red(w):
    stack = []
    for y in w:
        if stack and stack[-1] == inv_letter(y):
            stack.pop()
        else:
            stack.append(y)
    return tuple(stack)


def is_reduced(w):
    return all(w[k + 1] != inv_letter(w[k]) for k in range(len(w) - 1))


def inv(w):
    return tuple(inv_letter(y) for y in reversed(w))


def mul(*ws):
    out = ()
    for w in ws:
        out = red(out + w)
    return out


def power(w, n):
    base = w if n >= 0 else inv(w)
    out = ()
    for _ in range(abs(n)):
        out = mul(out, base)
    return out


LETTERS = [("a", 1), ("a", -1), ("b", 1), ("b", -1)]


def reduced_words(max_len, letters=LETTERS):
    out = [()]
    layer = [()]
    for _ in range(max_len):
        layer = [w + (y,) for w in layer for y in letters if not w or y != inv_letter(w[-1])]
        out += layer
    return out


def reduced_of_length(n, letters=LETTERS):
    return [w for w in reduced_words(n, letters) if len(w) == n]


def is_cyc_reduced(w):
    return is_reduced(w) and (len(w) == 0 or w[-1] != inv_letter(w[0]))


def cyclic_reduction(w):
    """Return (u, c) with rho(w) = u c u^-1 as words and c cyclically reduced."""
    w = red(w)
    k = 0
    while len(w) - 2 * k >= 2 and w[len(w) - 1 - k] == inv_letter(w[k]):
        k += 1
    u, c = w[:k], w[k:len(w) - k]
    assert u + c + inv(u) == w and is_cyc_reduced(c)
    return u, c


def rot(w, k):
    if not w:
        return w
    k %= len(w)
    return w[k:] + w[:k]


def rotations(w):
    return {rot(w, k) for k in range(max(len(w), 1))}


def primitive_root_word(c):
    """Shortest word z with c = z^m as words."""
    n = len(c)
    for d in range(1, n + 1):
        if n % d == 0 and c[:d] * (n // d) == c:
            return c[:d]
    return c


def root(g):
    """(r, k) by statement 2 of grp.free.roots-in-free-groups."""
    u, c = cyclic_reduction(g)
    z = primitive_root_word(c)
    return mul(u, z, inv(u)), len(c) // len(z)


def conjugate_cr(c, d):
    """Decide conjugacy of two cyclically reduced words by rotations."""
    return d in rotations(c) if c else d == ()


def conjugate(g, h):
    return conjugate_cr(cyclic_reduction(g)[1], cyclic_reduction(h)[1])


def commute(u, v):
    return mul(u, v) == mul(v, u)


def done(unit, partial=False):
    print("ok", unit + (" (instances)" if partial else ""))


ALL4 = reduced_words(4)
ALL5 = reduced_words(5)
ALL6 = reduced_words(6)

# --- grp.free.pair-commuting-pairs-in-z2-and-f2 ----------------------------------------
# Z x Z: (2, 0) and (0, 3) are not both multiples of one (x, y)
assert not [(x, y) for x in range(-6, 7) for y in range(-6, 7)
            if any(k * x == 2 and k * y == 0 for k in range(-6, 7))
            and any(m * x == 0 and m * y == 3 for m in range(-6, 7))]
a, b, A, B = W("a"), W("b"), W("A"), W("B")
for u, v, t, i, j in ((power(a, 2), power(a, 3), a, 2, 3),
                      (W("a b a b"), W("a b"), W("a b"), 2, 1),
                      (W("b a^2 B"), W("b a^-5 B"), W("b a B"), 2, -5)):
    assert commute(u, v) and power(t, i) == u and power(t, j) == v
assert mul(W("b a^2 B"), W("b a^-5 B")) == W("b a^-3 B")
assert mul(W("a b a b"), W("a b")) == W("a b a b a b")
assert not commute(a, b)
done("grp.free.pair-commuting-pairs-in-z2-and-f2")

# --- grp.free.cyclically-reduced-word (instances) ---------------------------------------
for w in ALL6:
    u, c = cyclic_reduction(w)
    assert (c == ()) == (w == ())
    # uniqueness: no other split u' c' u'^-1 with c' cyclically reduced
    for k in range(len(w) // 2 + 1):
        u2, c2 = w[:k], w[k:len(w) - k]
        if u2 + c2 + inv(u2) == w and is_cyc_reduced(c2):
            assert (u2, c2) == (u, c)
    if w and is_cyc_reduced(w):
        assert is_reduced(w + w) and all(is_cyc_reduced(r) for r in rotations(w))
done("grp.free.cyclically-reduced-word", partial=True)

# --- grp.free.rotations-of-a-word (instances) -------------------------------------------
for c in reduced_words(6) + [tuple(p) for n in range(1, 9) for p in product("xy", repeat=n)]:
    if not c:
        continue
    n = len(c)
    P = [k for k in range(n) if rot(c, k) == c]
    d = min(k for k in range(1, n + 1) if rot(c, k) == c)
    assert n % d == 0 and P == list(range(0, n, d)) and c == c[:d] * (n // d)
    assert len(rotations(c)) == d and primitive_root_word(c) == c[:d]
    for s in range(1, n + 1):
        if n % s == 0 and c[:s] * (n // s) == c:
            assert s % d == 0
for x in reduced_words(4):
    for y in reduced_words(4):
        if x + y == y + x and x and y:
            z = primitive_root_word(x + y)
            assert len(x) % len(z) == 0 and x == z * (len(x) // len(z)) and y == z * (len(y) // len(z))
done("grp.free.rotations-of-a-word", partial=True)

# --- grp.free.free-groups-torsion-free (instances) --------------------------------------
for g in ALL5[1:]:
    u, c = cyclic_reduction(g)
    assert power(g, 0) == ()
    for n in (-4, -3, -2, -1, 1, 2, 3, 4):
        cn = c * n if n >= 0 else inv(c) * (-n)
        assert power(g, n) == u + cn + inv(u) and len(power(g, n)) == 2 * len(u) + abs(n) * len(c)
        assert len(power(g, n)) >= abs(n)
done("grp.free.free-groups-torsion-free", partial=True)

# --- grp.free.conjugacy-in-free-groups (instances) --------------------------------------
cr3 = [w for w in reduced_words(3) if w and is_cyc_reduced(w)]
for c in cr3:
    for d in cr3:
        # all conjugators of length <= 5 with g c g^-1 = d
        found = {g for g in ALL5 if mul(g, c, inv(g)) == d}
        if d in rotations(c):
            assert found
        else:
            assert not found
        # every conjugator found has the form d^k p with d = p q and c = q p
        n = len(d)
        for g in found:
            ok = False
            for k in range(-6, 7):
                for j in range(n):
                    p, q = d[:j], d[j:]
                    if q + p == c and mul(power(d, k), p) == g:
                        ok = True
            assert ok
# least length in a conjugacy class is attained exactly at the cyclically reduced elements (instances)
for g in ALL4[1:]:
    c = cyclic_reduction(g)[1]
    cls = {mul(h, g, inv(h)) for h in ALL4}
    m = min(len(x) for x in cls)
    assert m == len(c) and all(is_cyc_reduced(x) == (len(x) == m) for x in cls)
done("grp.free.conjugacy-in-free-groups", partial=True)

# --- grp.free.commuting-elements, grp.free.roots-in-free-groups, grp.free.centralisers-cyclic (instances)
# the proper powers h^j (j >= 2) of length <= 6; ell(h) <= ell(h^j), so h of length <= 6 suffices
PROPER = {x for h in ALL6 for j in range(2, 7) for x in [power(h, j)] if len(x) <= 6}
for g in ALL6[1:]:
    r, k = root(g)
    assert power(r, k) == g and k >= 1 and r not in PROPER
    assert (g in PROPER) == (k >= 2)
for g in ALL4[1:]:
    r, k = root(g)
    cent = {h for h in ALL6 if commute(h, g)}
    powers_r = {power(r, i) for i in range(-6, 7)}
    assert cent == {h for h in powers_r if len(h) <= 6}
for u in ALL4[1:]:
    for v in ALL4[1:]:
        if commute(u, v):
            ru, rv = root(u)[0], root(v)[0]
            assert ru == rv or ru == inv(rv)
for u in ALL4:
    for v in ALL4:
        if u != v:
            for n in (1, 2, 3, -2):
                assert power(u, n) != power(v, n)
done("grp.free.commuting-elements", partial=True)
done("grp.free.roots-in-free-groups", partial=True)
done("grp.free.centralisers-cyclic", partial=True)

# --- grp.free.paths-in-the-tree and grp.free.axis-of-a-cyclically-reduced-word (instances)
def dist(r, s):
    return len(mul(inv(r), s))


def axis(c, lo, hi):
    n = len(c)
    out = {}
    for i in range(lo, hi + 1):
        k, j = divmod(i, n)
        out[i] = mul(power(c, k), c[:j])
    return out


for c in cr3:
    n = len(c)
    ax = axis(c, -12, 12)
    assert len(set(ax.values())) == len(ax)
    assert all(dist(ax[i], ax[j]) == abs(i - j) for i in ax for j in ax)
    assert all(mul(c, ax[i]) == ax[i + n] for i in range(-12, 13 - n))
    for r in ALL4:
        m = min(dist(r, x) for x in ax.values())
        assert dist(r, mul(c, r)) == n + 2 * m
done("grp.free.paths-in-the-tree", partial=True)
done("grp.free.axis-of-a-cyclically-reduced-word", partial=True)

# --- grp.free.eg-cyclic-reduction ------------------------------------------------------
assert cyclic_reduction(W("a b a B A")) == (W("a b"), W("a"))
assert mul(W("a b"), W("a"), inv(W("a b"))) == W("a b a B A")
assert cyclic_reduction(W("A b a b a")) == (W("A"), W("b a b"))
assert W("A") + W("b a b") + W("a") == W("A b a b a")
assert cyclic_reduction(W("a b A B")) == ((), W("a b A B"))
done("grp.free.eg-cyclic-reduction")

# --- grp.free.eg-deciding-conjugacy -------------------------------------------------------
c1 = W("a b A b")
assert is_cyc_reduced(c1) and is_cyc_reduced(W("b b")) and not conjugate(c1, W("b^2"))


def exponent_sum(w, x):
    return sum(e for s, e in w if s == x)


assert exponent_sum(c1, "a") == 0 == exponent_sum(W("b^2"), "a")
assert exponent_sum(c1, "b") == 2 == exponent_sum(W("b^2"), "b")
assert rotations(W("a a b")) == {W("a a b"), W("a b a"), W("b a a")}
assert mul(W("a b"), W("a a b"), inv(W("a b"))) == W("a b a")
assert rotations(W("a b")) == {W("a b"), W("b a")} and not conjugate(W("a b"), W("a B"))
done("grp.free.eg-deciding-conjugacy")

# --- grp.free.eg-centralisers ------------------------------------------------------------
assert root(W("a b a b")) == (W("a b"), 2)
assert {h for h in ALL6 if commute(h, W("a b a b"))} == {power(W("a b"), i) for i in range(-3, 4)}
assert root(W("b a^6 B")) == (W("b a B"), 6)
assert {h for h in ALL5 if commute(h, W("b a^6 B"))} == {power(W("b a B"), i) for i in range(-3, 4)
                                                          if len(power(W("b a B"), i)) <= 5}
done("grp.free.eg-centralisers")

# --- grp.free.eg-solving-equations ------------------------------------------------------
assert {x for x in ALL5 if power(x, 2) == W("a b a b")} == {W("a b")}
assert {x for x in ALL5 if power(x, 3) == W("a^6")} == {W("a^2")}
assert {x for x in ALL5 if commute(x, a)} == {power(a, i) for i in range(-5, 6)}
assert not [x for x in ALL6 if mul(x, a, inv(x)) == b]
done("grp.free.eg-solving-equations")

# --- grp.free.eg-axes-in-the-tree ---------------------------------------------------------
ab = W("a b")
ax = axis(ab, -3, 4)
assert [ax[i] for i in range(-3, 5)] == [W("B A B"), W("B A"), W("B"), (), W("a"), W("a b"), W("a b a"), W("a b a b")]
assert b not in axis(ab, -20, 20).values() and A not in axis(ab, -20, 20).values()
assert dist(b, mul(ab, b)) == 4 and mul(B, ab, b) == W("B a b b")
assert dist(A, mul(ab, A)) == 4 and mul(a, ab, A) == W("a a b A")
assert mul(b, ab, B) == W("b a") and dist(B, mul(ab, B)) == 2
bab = W("b a B")
for k in range(-4, 5):
    r = mul(b, power(a, k))
    assert mul(inv(r), bab, r) == a
assert dist((), bab) == 3
mins = {r for r in ALL4 if dist(r, mul(bab, r)) == 1}
assert mins == {mul(b, power(a, k)) for k in range(-3, 4)}
done("grp.free.eg-axes-in-the-tree")


# --- grp.free.eg-z2-and-klein-bottle-group and grp.free.false-roots-unique-in-torsion-free-groups
# maps (x, y) -> (x + m, s y + n) of the plane, stored as (m, s, n); composition applies the right map first
def kc(f, g):
    m1, s1, n1 = f
    m2, s2, n2 = g
    return (m1 + m2, s1 * s2, s1 * n2 + n1)


def kinv(f):
    m, s, n = f
    return (-m, s, -s * n)


def kapply(f, p):
    m, s, n = f
    return (p[0] + m, s * p[1] + n)


KE = (0, 1, 0)
alpha, beta = (0, 1, 1), (1, -1, 0)
assert kapply(alpha, (3, 5)) == (3, 6) and kapply(beta, (3, 5)) == (4, -5)
assert kc(beta, kc(alpha, kinv(beta))) == kinv(alpha)
b2 = kc(beta, beta)
assert b2 == (2, 1, 0)
assert kc(b2, alpha) == kc(alpha, b2) and kc(b2, beta) == kc(beta, b2)
assert kc(alpha, beta) != kc(beta, alpha)
assert kapply(kc(alpha, beta), (0, 0)) == (1, 1) and kapply(kc(beta, alpha), (0, 0)) == (1, -1)
ba = kc(beta, alpha)
assert kc(ba, ba) == b2 and ba != beta
# every element generated has s = (-1)^m, and is the identity only if it is (0, 1, 0) (instances)
elems = {KE}
frontier = [KE]
for _ in range(5):
    new = []
    for f in frontier:
        for gen in (alpha, beta, kinv(alpha), kinv(beta)):
            h = kc(gen, f)
            if h not in elems:
                elems.add(h)
                new.append(h)
    frontier = new
for f in elems:
    m, s, n = f
    assert s == (-1) ** (m % 2)
    p = KE
    for k in range(1, 7):
        p = kc(f, p)
        assert p != KE or f == KE
done("grp.free.eg-z2-and-klein-bottle-group")
done("grp.free.false-roots-unique-in-torsion-free-groups")

# --- grp.free.false-cyclically-reduced-conjugates-are-equal -----------------------------
assert is_cyc_reduced(ab) and is_cyc_reduced(W("b a")) and mul(A, ab, a) == W("b a") and ab != W("b a")
done("grp.free.false-cyclically-reduced-conjugates-are-equal")

# --- grp.free.false-conjugates-have-equal-length --------------------------------------------
assert mul(b, a, B) == W("b a B") and len(W("b a B")) == 3 and len(a) == 1
done("grp.free.false-conjugates-have-equal-length")


# --- grp.free.false-torsion-free-two-generator-is-free ------------------------------------
# affine maps x -> s x + t of Q, stored as (s, t); composition applies the right map first
def ac(f, g):
    return (f[0] * g[0], f[0] * g[1] + f[1])


def ainv(f):
    return (1 / f[0], -f[1] / f[0])


ONE = Fraction(1)
f_map, g_map = (ONE, ONE), (Fraction(2), Fraction(0))
assert ac(f_map, g_map) == (2, 1) and ac(g_map, f_map) == (2, 2)
for k in range(0, 8):
    gk = (Fraction(2) ** k, Fraction(0))
    hk = ac(ainv(gk), ac(f_map, gk))
    assert hk == (ONE, Fraction(1, 2 ** k))
    p = (ONE, Fraction(0))
    for _ in range(2 ** k):
        p = ac(hk, p)
    assert p == f_map
assert ac(g_map, ac(f_map, ainv(g_map))) == ac(f_map, f_map)
# an element x -> 2^k x + c of finite order is the identity (instances)
for k in range(-3, 4):
    for c in (Fraction(0), Fraction(1, 2), Fraction(-3), Fraction(5, 4)):
        f = (Fraction(2) ** k, c)
        p = (ONE, Fraction(0))
        for n in range(1, 7):
            p = ac(f, p)
            assert p != (ONE, Fraction(0)) or (k == 0 and c == 0)
done("grp.free.false-torsion-free-two-generator-is-free")

# --- grp.free.false-proper-power-seen-in-the-reduced-word --------------------------------
w = W("a b b A")
assert power(W("a b A"), 2) == w
assert primitive_root_word(w) == w
assert root(w) == (W("a b A"), 2)
done("grp.free.false-proper-power-seen-in-the-reduced-word")

# --- grp.free.false-free-times-z-is-free (in F(a, b) x Z, written as pairs) ----------------
def pc(p, q):
    return (mul(p[0], q[0]), p[1] + q[1])


t, xa, xb = ((), 1), (a, 0), (b, 0)
assert pc(t, xa) == pc(xa, t) and pc(t, xb) == pc(xb, t) and pc(xa, xb) != pc(xb, xa)
done("grp.free.false-free-times-z-is-free")

# --- x.grp.free.cyclic-reduction.01 -----------------------------------------------------
assert cyclic_reduction(W("a B a b A")) == (W("a B"), a)
assert cyclic_reduction(W("b a^2 b A B")) == (W("b a"), W("a b"))
assert cyclic_reduction(W("a b A B")) == ((), W("a b A B"))
assert red(W("a b B a b A A")) == W("a a b A A")
assert cyclic_reduction(W("a b B a b A A")) == (W("a a"), b)
done("x.grp.free.cyclic-reduction.01")

# --- x.grp.free.cyclic-reduction.02 -----------------------------------------------------
assert mul(W("a^2"), W("B a^2"), W("a^-2")) == W("a^2 B")
assert not conjugate(W("a b A B"), W("b a B A"))
assert rotations(W("a b A B")) == {W("a b A B"), W("b A B a"), W("A B a b"), W("B a b A")}
assert cyclic_reduction(W("B a b b a b")) == (B, W("a b b a"))
assert W("a b b a") in rotations(W("a a b b"))
g2 = W("B a b^2")
assert mul(g2, W("a^2 b^2"), inv(g2)) == W("B a b b a b")
assert not conjugate(W("a b A b"), W("b b"))
done("x.grp.free.cyclic-reduction.02")

# --- x.grp.free.cyclic-reduction.03 -----------------------------------------------------
for n, words_, classes in ((2, 12, 8), (3, 28, 12)):
    cr = [w for w in reduced_of_length(n) if is_cyc_reduced(w)]
    assert len(cr) == words_
    assert len({frozenset(rotations(w)) for w in cr}) == classes
    # each rotation class is a conjugacy class of cyclically reduced elements (instances)
    for w in cr:
        assert {v for v in cr if conjugate(w, v)} == rotations(w)
done("x.grp.free.cyclic-reduction.03")

# --- x.grp.free.cyclic-reduction.04 ------------------------------------------------------
assert conjugate(a, W("b a B")) and len(W("b a B")) != len(a)
assert root(W("a b A B")) == (W("a b A B"), 1)
u, v = W("a b A"), W("b a b")
assert mul(v, u) == mul(inv(u), mul(u, v), u)
assert commute(power(a, 2), power(a, 3))
done("x.grp.free.cyclic-reduction.04")

# --- x.grp.free.cyclic-reduction.05 ------------------------------------------------------
assert root(W("a b A B a b A B")) == (W("a b A B"), 2)
assert rot(W("a b A B a b A B"), 1) != W("a b A B a b A B") and rot(W("a b A B a b A B"), 2) != W("a b A B a b A B")
assert is_reduced(W("A b a b a b a a")) and root(W("A b a b a b a a")) == (W("A b a a"), 3)
assert power(W("A b a^2"), 3) == W("A b a b a b a^2")
assert cyclic_reduction(W("b a a b a a B")) == (b, W("a a b a a")) and root(W("b a a b a a B"))[1] == 1
for g in (W("a b A B a b A B"), W("A b a b a b a a"), W("b a a b a a B")):
    r = root(g)[0]
    assert {h for h in ALL5 if commute(h, g)} == {power(r, i) for i in range(-5, 6) if len(power(r, i)) <= 5}
done("x.grp.free.cyclic-reduction.05")

# --- x.grp.free.cyclic-reduction.06 ------------------------------------------------------
assert {x for x in ALL5 if power(x, 2) == W("a b b a b b")} == {W("a b b")}
assert not [x for x in ALL5 if power(x, 2) == W("a b A B")]
assert {x for x in ALL5 if power(x, 4) == W("b a^8 B")} == {W("b a^2 B")}
assert root(W("a b b a b b")) == (W("a b b"), 2) and root(W("b a^8 B")) == (W("b a B"), 8)
assert [x for x in ALL6 if commute(x, W("b b")) and commute(x, ab)] == [()]
done("x.grp.free.cyclic-reduction.06")

# --- x.grp.free.cyclic-reduction.07 ------------------------------------------------------
c7, d7 = W("a a b"), W("a b a")
facts = [(d7[:j], d7[j:]) for j in range(len(d7) + 1) if d7[j:] + d7[:j] == c7]
assert facts == [(W("a b"), a)]
conj = {g for g in ALL6 if mul(g, c7, inv(g)) == d7}
assert conj == {mul(power(d7, k), W("a b")) for k in range(-3, 3) if len(mul(power(d7, k), W("a b"))) <= 6}
assert mul(power(d7, -1), W("a b")) == A and mul(A, c7, a) == d7
assert mul(d7, W("a b")) == W("a b a a b") and mul(power(d7, -2), W("a b")) == W("A B A A")
assert min(len(g) for g in conj) == 1
assert len(conj) == 4
done("x.grp.free.cyclic-reduction.07")

# --- x.grp.free.cyclic-reduction.11 ------------------------------------------------------
cr6 = [w for w in reduced_of_length(6) if is_cyc_reduced(w)]
counts = {len(rotations(w)) for w in cr6}
assert counts == {1, 2, 3, 6}
assert len(rotations(W("a^6"))) == 1 and len(rotations(W("a b a b a b"))) == 2
assert len(rotations(W("a a b a a b"))) == 3 and len(rotations(W("a^5 b"))) == 6
assert all(is_cyc_reduced(w) for w in (W("a^6"), W("a b a b a b"), W("a a b a a b"), W("a^5 b")))
done("x.grp.free.cyclic-reduction.11")

# --- x.grp.free.cyclic-reduction.17 (the map of part (c)) ---------------------------------
assert ac(g_map, ac(f_map, ainv(g_map))) == (ONE, Fraction(2))
done("x.grp.free.cyclic-reduction.17 (part (c) only)", partial=True)

# --- x.grp.free.cyclic-reduction.18 (instances) -------------------------------------------
# For pairs (u, v) of short words that do not commute, no reduced relator of length 1 to 4 vanishes.
S, T = ("s", 1), ("t", 1)
rel_letters = [S, inv_letter(S), T, inv_letter(T)]
relators = [r for r in reduced_words(4, rel_letters) if r]


def substitute(r, u, v):
    out = ()
    for sym, e in r:
        base = u if sym == "s" else v
        out = mul(out, base if e == 1 else inv(base))
    return out


pairs = [(u, v) for u in reduced_words(3)[1:] for v in reduced_words(2)[1:] if not commute(u, v)]
for u, v in pairs:
    assert all(substitute(r, u, v) != () for r in relators)
for u, v in [(a, power(a, 2)), (ab, W("a b a b")), (W("b a B"), W("b a^-2 B"))]:
    assert substitute(W("s t S T"), u, v) == ()
done("x.grp.free.cyclic-reduction.18 (relators up to length 4, non-commuting pairs of length up to 3 and 2)", partial=True)
