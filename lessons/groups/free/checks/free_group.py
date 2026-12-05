"""Checks of the concrete claims in 04-free-group.md.

Run from the cluster directory: python3 checks/free_group.py
Needs sympy (pip install sympy). Points of permutations are numbered from 0 here, from 1 in the lesson.
Lines ending "(instances)" check instances of a general claim only; they do not earn the mark `script`.

Words are tuples of letters; a letter is a pair (symbol, sign) with sign +1 or -1.
"""
from itertools import product
from math import gcd

from sympy.combinatorics import Permutation, PermutationGroup


# --- words ---------------------------------------------------------------------------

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


def red(w):
    stack = []
    for letter in w:
        if stack and stack[-1][0] == letter[0] and stack[-1][1] == -letter[1]:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def is_reduced(w):
    return all(not (w[k][0] == w[k + 1][0] and w[k][1] == -w[k + 1][1]) for k in range(len(w) - 1))


def inv(w):
    return tuple((s, -e) for s, e in reversed(w))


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


def reduced_words(symbols, max_len):
    letters = [(s, e) for s in symbols for e in (1, -1)]
    words = [()]
    layer = [()]
    for _ in range(max_len):
        nxt = []
        for w in layer:
            for y in letters:
                if not w or not (w[-1][0] == y[0] and w[-1][1] == -y[1]):
                    nxt.append(w + (y,))
        words += nxt
        layer = nxt
    return words


def substitute(w, images):
    """Value in F of a symbol word w, the symbols naming the words in `images`."""
    out = ()
    for s, e in w:
        out = mul(out, images[s] if e == 1 else inv(images[s]))
    return out


def concat_sub(w, images):
    """The concatenation (without reducing) of the substituted pieces."""
    out = ()
    for s, e in w:
        out = out + (images[s] if e == 1 else inv(images[s]))
    return out


# --- permutations (lesson's convention: right to left) ---------------------------------

def perm(cycles, n=3):
    return Permutation([[i - 1 for i in c] for c in cycles], size=n)


def after(*gs):
    """The lesson's product g1 g2 ... gn: apply gn first (sympy's a * b applies a first)."""
    out = gs[-1]
    for g in reversed(gs[:-1]):
        out = out * g
    return out


E3 = perm([])
S3 = list(PermutationGroup([perm([[1, 2]]), perm([[1, 2, 3]])]).generate())
assert len(S3) == 6


def evaluate(w, images, mult, inverse, identity):
    out = identity
    for s, e in w:
        g = images[s] if e == 1 else inverse(images[s])
        out = mult(out, g)
    return out


def ev_s3(w, images):
    return evaluate(w, images, lambda g, h: after(g, h), lambda g: g ** -1, E3)


def ev_z(w, images):
    return evaluate(w, images, lambda g, h: g + h, lambda g: -g, 0)


def generated(gens, mult, identity):
    """Closure of a finite set under the product (enough for subgroups of finite groups)."""
    seen = {identity}
    frontier = [identity]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mult(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


def done(unit, partial=False):
    print("ok", unit, "(instances)" if partial else "")


a12, c123, c132 = perm([[1, 2]]), perm([[1, 2, 3]]), perm([[1, 3, 2]])
t23, t13 = perm([[2, 3]]), perm([[1, 3]])

# --- grp.free.pair-maps-out-of-z-and-z-squared -------------------------------------
assert len(S3) == 6                     # homomorphisms Z -> S3, one per element
pairs = list(product(S3, S3))
assert len(pairs) == 36
commuting = [(g, h) for g, h in pairs if after(g, h) == after(h, g)]
assert len(commuting) == 18
for g in S3:
    c = sum(1 for h in S3 if after(g, h) == after(h, g))
    order = g.order()
    assert c == {1: 6, 2: 2, 3: 3}[order]
assert after(a12, c123) == t23 and after(c123, a12) == t13
done("grp.free.pair-maps-out-of-z-and-z-squared")

# for every commuting pair, (m, n) -> g^m h^n respects addition on a box (instances)
for g, h in commuting:
    f = lambda m, n: after(g ** m, h ** n)
    for m, n, m2, n2 in product(range(-2, 3), repeat=4):
        assert f(m + m2, n + n2) == after(f(m, n), f(m2, n2))
done("grp.free.pair-maps-out-of-z-and-z-squared: commuting pairs extend", partial=True)

# --- grp.free.reduced-words-form-a-group (Proof A, Steps 1 and 3; associativity) -----
R4 = reduced_words("ab", 4)
letters = [(s, e) for s in "ab" for e in (1, -1)]


def lam(y, w):
    if w and w[0] == (y[0], -y[1]):
        return w[1:]
    return (y,) + w


for y in letters:
    yinv = (y[0], -y[1])
    for w in R4:
        assert is_reduced(lam(y, w))
        assert lam(yinv, lam(y, w)) == w
for u in R4:
    out = ()
    for y in reversed(u):
        out = lam(y, out)
    assert out == u                                  # Step 3: lambda_u(empty) = u
R3 = reduced_words("ab", 3)
for u, v, w in product(R3, repeat=3):
    assert mul(mul(u, v), w) == mul(u, mul(v, w))
for u in R4:
    assert is_reduced(inv(u)) and mul(u, inv(u)) == () and mul(inv(u), u) == ()
done("grp.free.reduced-words-form-a-group: Steps 1 and 3, associativity, inverses", partial=True)

# --- grp.free.eg-computing-in-f2 ---------------------------------------------------
u, v = W("a b A"), W("a B a^2")
assert mul(u, v) == W("a^3") and len(mul(u, v)) == 3 and len(u) == 3 and len(v) == 4
assert u + v != red(u + v) and len(u) + len(v) - 2 * 2 == 3
assert mul(v, u) == W("a B a^3 b A") == v + u and len(mul(v, u)) == 7
assert inv(u) == W("a B A") and inv(v) == W("a^-2 b A")
assert mul(u, u) == W("a b^2 A")
fimg = {"a": a12, "b": c123}
assert ev_s3(u, fimg) == c132
assert ev_s3(v, fimg) == t13
assert after(c132, t13) == a12 == ev_s3(W("a^3"), fimg) == ev_s3(mul(u, v), fimg)
assert ev_s3(W("a b A B"), fimg) == c123 and c123 != E3
done("grp.free.eg-computing-in-f2")

# --- grp.free.eg-small-free-groups (instances) -------------------------------------
for k in range(1, 8):
    assert sum(1 for w in reduced_words("ab", k) if len(w) == k) == 4 * 3 ** (k - 1)
for m, n in product(range(-6, 7), repeat=2):
    assert mul(power(W("x"), m), power(W("x"), n)) == power(W("x"), m + n)
assert len(set(power(W("x"), n) for n in range(-6, 7))) == 13
done("grp.free.eg-small-free-groups", partial=True)

# --- grp.free.eg-homs-from-f2-counted ----------------------------------------------
C2 = [0, 1]
assert len(list(product(C2, C2))) == 4
assert sum(1 for g, h in product(C2, C2) if (g, h) != (0, 0)) == 3
for w in reduced_words("ab", 5):                    # the pair (1, 1) gives length mod 2
    assert ev_z(w, {"a": 1, "b": 1}) % 2 == len(w) % 2
s3_onto = [(g, h) for g, h in pairs if len(generated([g, h], after, E3)) == 6]
assert len(s3_onto) == 18
for m, n in product(range(-6, 7), repeat=2):        # image of (m, n) is gcd(m, n) Z
    image = {m * i + n * j for i, j in product(range(-12, 13), repeat=2)}
    assert (1 in image) == (gcd(m, n) == 1)
done("grp.free.eg-homs-from-f2-counted", partial=True)

# --- grp.free.eg-free-subgroups-of-f2 (instances) ----------------------------------
st = reduced_words("st", 6)
img_sq = {"s": W("a^2"), "t": W("b^2")}
img_abba = {"s": W("a b"), "t": W("b a")}
for w in st[1:]:
    c = concat_sub(w, img_sq)
    assert is_reduced(c) and c
    c = concat_sub(w, img_abba)
    assert is_reduced(c) and len(c) == 2 * len(w)
done("grp.free.eg-free-subgroups-of-f2", partial=True)

# --- grp.free.eg-non-examples --------------------------------------------------------
assert after(a12, c123) != after(c123, a12)
done("grp.free.eg-non-examples: the S3 images do not commute")

# --- grp.free.free-group-small-rank -------------------------------------------------
# Proof B: images in S3
assert after(a12, c123) == t23 and after(c123, a12) == t13
done("grp.free.free-group-small-rank.proof-map-onto-a-non-abelian-group")
# statement 3: what commutes with a is a power of a (instances)
R6 = reduced_words("ab", 6)
for w in R6:
    if mul(w, W("a")) == mul(W("a"), w):
        assert all(s == "a" for s, _ in w) and len({e for _, e in w}) <= 1
assert mul(W("a b"), ()) != mul(W("b a"), ())
done("grp.free.free-group-small-rank: centraliser of a letter", partial=True)

# --- false statements --------------------------------------------------------------
assert mul(power(W("a^2"), 3), power(W("a^3"), -2)) == ()
assert mul(W("a^3"), inv(W("a^2"))) == W("a")
assert is_reduced(W("s^3 t^-2"))
done("grp.free.false-generating-set-of-free-group-is-a-basis")

assert after(a12, c123) == t23 and after(c123, a12) == t13 and t23 != t13
done("grp.free.false-z-squared-is-free")

assert is_reduced(W("s t P"))
assert substitute(W("s t P"), {"s": W("a"), "t": W("b"), "p": W("a b")}) == ()
done("grp.free.false-three-elements-rank-three")

# Z x C2 -> C2: f1 = 0 and f2 = projection to C2; both homomorphisms on a range, both send (1, 0) to 0
f1 = lambda m, c: 0
f2 = lambda m, c: c
for f in (f1, f2):
    for (m, c), (m2, c2) in product(product(range(-4, 5), C2), repeat=2):
        assert f(m + m2, (c + c2) % 2) == (f(m, c) + f(m2, c2)) % 2
    assert f(1, 0) == 0
assert f1(0, 1) != f2(0, 1)
# (0, 1) has order 2 in Z x C2: it is not (0, 0), and (0, 1) + (0, 1) = (0, 0)
assert (0, 1) != (0, 0) and (0 + 0, (1 + 1) % 2) == (0, 0)
done("grp.free.false-free-on-image-of-a-non-injective-map")

# (m, c) -> h^m is a homomorphism Z x C2 -> H sending (1, 0) to h, for H = S3 and every h (instances)
for h in S3:
    hp = lambda m: h ** m
    assert hp(1) == h
    for (m, c), (m2, c2) in product(product(range(-4, 5), C2), repeat=2):
        assert hp(m + m2) == after(hp(m), hp(m2))
done("grp.free.false-free-on-image-of-a-non-injective-map: every map extends", partial=True)

for n in range(-6, 7):
    assert (power(W("a"), n) == ()) == (n == 0)
g1 = lambda w: ev_z(w, {"a": 0, "b": 0})
g2 = lambda w: ev_z(w, {"a": 0, "b": 1})
assert g1(W("a")) == g2(W("a")) == 0 and g1(W("b")) != g2(W("b"))
done("grp.free.false-relation-free-subset-is-a-basis")

# --- Exercise 1 ------------------------------------------------------------------------
u, v = W("a^2 B"), W("b A b")
assert mul(u, v) == W("a b")
assert mul(v, u) == W("b A b a^2 B") and len(mul(v, u)) == 6
assert inv(u) == W("b a^-2") and inv(v) == W("B a B")
assert mul(u, v, inv(u)) == W("a b^2 a^-2")
assert mul(v, v) == W("b A b^2 A b")
done("x.grp.free.free-group.01")

# --- Exercise 2 ------------------------------------------------------------------------
gimg = {"a": 2, "b": -3}
w1, w2, w3 = W("b a B"), power(W("a b"), 3), W("a b A B")
w4 = mul(power(W("a b"), 2), power(W("b a"), -2))
assert w4 == W("a b a b A B A B") and is_reduced(w4)
assert ev_s3(W("a b"), fimg) == t23 and ev_s3(W("b a"), fimg) == t13
assert ev_s3(w1, fimg) == t23
assert ev_s3(w2, fimg) == t23
assert ev_s3(w3, fimg) == c123
assert ev_s3(w4, fimg) == E3
assert [ev_z(w, gimg) for w in (w1, w2, w3, w4)] == [2, -3, 0, 0]
done("x.grp.free.free-group.02")

# --- Exercise 3 ------------------------------------------------------------------------
def count(G, n, mult, identity):
    tuples = list(product(G, repeat=n))
    onto = sum(1 for t in tuples if len(generated(list(t), mult, identity)) == len(G))
    return len(tuples), onto


add2 = lambda x, y: (x + y) % 2
add3 = lambda x, y: (x + y) % 3
V4 = [(0, 0), (0, 1), (1, 0), (1, 1)]
addv = lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)
assert count([0, 1], 3, add2, 0) == (8, 7)
assert count([0, 1, 2], 2, add3, 0) == (9, 8)
assert count(V4, 2, addv, (0, 0)) == (16, 6)
nonid = [g for g in V4 if g != (0, 0)]
assert len(nonid) == 3 and all(addv(g, g) == (0, 0) for g in nonid)
assert all({p, q, addv(p, q)} == set(nonid) for p in nonid for q in nonid if p != q)
assert count(S3, 3, after, E3) == (216, 168)
done("x.grp.free.free-group.03")

# --- Exercise 4 ------------------------------------------------------------------------
x, y = W("x"), W("y")
assert mul(x, x) != y
assert ev_z(W("x^2"), {"x": 1, "y": 0}) == 2 and ev_z(y, {"x": 1, "y": 0}) == 0
assert mul(x, y, inv(x)) != y and len(mul(x, y, inv(x))) == 3
assert ev_s3(W("x y X"), {"x": a12, "y": c123}) == c132 != c123
assert mul(W("x^2"), W("y^2")) == W("x x y y") != mul(W("y^2"), W("x^2")) == W("y y x x")
done("x.grp.free.free-group.04")

# --- Exercise 7: S3 x Z, g = ((1 2), 1), h = ((1 2 3), 1) ---------------------------
def dmul(p, q):
    return (after(p[0], q[0]), p[1] + q[1])


def dinv(p):
    return (p[0] ** -1, -p[1])


g, h = (a12, 1), (c123, 1)
for n in range(1, 8):
    gn, hn = (E3, 0), (E3, 0)
    for _ in range(n):
        gn, hn = dmul(gn, g), dmul(hn, h)
    assert gn[1] == n and hn[1] == n
assert dmul(dinv(g), h) == (t23, 0)
assert dmul(h, dinv(g)) == (t13, 0)
assert len(generated([t23, t13], after, E3)) == 6
transpositions = [g for g in S3 if g.order() == 2]
proper = {frozenset(generated([g], after, E3)) for g in S3}       # S3 is not cyclic: these are
assert all(len(H) < 6 for H in proper) and len(proper) == 5     # the five proper subgroups
assert all(sum(1 for t in transpositions if t in H) <= 1 for H in proper)
assert dmul(dinv((a12, 0)), g) == (E3, 1)
g2 = dmul(g, g)
assert g2 == (E3, 2)
assert all(dmul(g2, (s, 0)) == dmul((s, 0), g2) for s in S3)
rel = W("s^2 t s^-2 T")
assert is_reduced(rel)
val = (E3, 0)
for s, e in rel:
    base = g if s == "s" else h
    val = dmul(val, base if e == 1 else dinv(base))
assert val == (E3, 0)
done("x.grp.free.free-group.07")

# --- Exercise 8 ------------------------------------------------------------------------
u, v, w = W("a b"), W("B"), W("A")
c, d, m = W("b"), (), ()
assert u == W("a") + c and v == inv(c) + m + d and w == inv(d) + W("A")
assert len(c) + len(d) <= len(v)
assert not is_reduced(W("a") + m + W("A"))
assert mul(mul(u, v), w) == () == mul(u, mul(v, w))
done("x.grp.free.free-group.08")

# --- Exercise 11(c) and 15(a): formulas for powers (instances) -----------------------
for n in range(1, 9):
    assert power(W("a b A"), n) == W(f"a b^{n} A")
    assert power(W("b a B"), n) == W(f"b a^{n} B")
    assert power(W("b a B"), -n) == W(f"b a^-{n} B")
done("x.grp.free.free-group.11", partial=True)

# --- Exercise 12 -----------------------------------------------------------------------
u, v = W("a b A"), W("a B A")
assert u != v and mul(u, v) == ()
assert ev_s3(W("a^2"), fimg) == E3 and a12 != c123
done("x.grp.free.free-group.12")

# --- Exercise 15 -----------------------------------------------------------------------
img = {"s": W("a"), "t": W("b a B")}
for w in st[1:]:
    assert substitute(w, img) != ()
img_b = {"s": W("a^2"), "t": W("b"), "p": W("a b^2")}
assert is_reduced(W("S p T T p T T")) and substitute(W("p T T"), img_b) == W("a")
assert substitute(W("S p T T p T T"), img_b) == ()
assert mul(W("a b^2"), inv(W("b^2"))) == W("a")
assert mul(W("a b A"), W("a b A")) == W("a b^2 A")
assert substitute(W("p p Q"), {"p": W("a b A"), "q": W("a b^2 A")}) == ()
done("x.grp.free.free-group.15", partial=True)

# --- Exercise 17 (instances) -------------------------------------------------------
sig_a = lambda w: ev_z(w, {"a": 1, "b": 0})
for w in R6:
    assert mul(w, W("a")) != mul(W("b"), w)
    assert sig_a(mul(w, W("a"))) == sig_a(w) + 1 and sig_a(mul(W("b"), w)) == sig_a(w)
    if mul(w, W("b")) == mul(W("b"), w) and mul(w, W("a^2")) == mul(W("a^2"), w):
        assert w == ()
done("x.grp.free.free-group.17", partial=True)
