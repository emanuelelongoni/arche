"""Checks of the concrete claims in 07-presentations.md.

Run from the cluster directory: python3 checks/presentations.py
Plain Python. Conventions:
- A word is a string of letters; a lower-case letter is a symbol and the same letter in upper case
  is its formal inverse ("abAB" is a b a^-1 b^-1). Symbols x_0, x_1, ... of the multiplication-table
  presentations are encoded the same way by single letters.
- Permutations are tuples of images of 0, 1, ..., n-1 (points numbered from 0 here, from 1 in the
  lesson), composed right to left as in the lesson: (g h)(i) = g(h(i)).
- Groups given by a finite presentation are enumerated by a small Todd-Coxeter (HLT) coset
  enumeration over the trivial subgroup; its coset table is then the Cayley graph of the group, and a
  word is a consequence of the relators exactly when tracing it from coset 0 returns to coset 0.
Lines ending "(instances only)" check instances of a general claim; they do not earn the mark `script`.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def done(unit):
    print("ok", unit)


# --- words ---------------------------------------------------------------------------------

def red(w):
    """The reduced form rho(w): delete inverse pairs."""
    out = []
    for x in w:
        if out and out[-1] == x.swapcase():
            out.pop()
        else:
            out.append(x)
    return "".join(out)


def inv(w):
    return "".join(x.swapcase() for x in reversed(w))


def conj(u, r, sign=1):
    """The word u r^sign u^-1."""
    return u + (r if sign == 1 else inv(r)) + inv(u)


def sigma(x, w):
    """Exponent sum of the symbol x in w."""
    return w.count(x) - w.count(x.upper())


def value(w, images, mul, one, inverse):
    out = one
    for x in w:
        g = images[x] if x.islower() else inverse(images[x.lower()])
        out = mul(out, g)
    return out


# --- permutations --------------------------------------------------------------------------

def P(cycles, n):
    img = list(range(n))
    for c in cycles:
        for k, x in enumerate(c):
            img[x - 1] = c[(k + 1) % len(c)] - 1
    return tuple(img)


def comp(g, h):
    return tuple(g[i] for i in h)


def pinv(g):
    out = [0] * len(g)
    for i, x in enumerate(g):
        out[x] = i
    return tuple(out)


def closure(gens, n):
    e = tuple(range(n))
    seen, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = comp(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


def pval(w, images, n):
    return value(w, images, comp, tuple(range(n)), pinv)


# --- Todd-Coxeter coset enumeration over the trivial subgroup --------------------------------

def enumerate_cosets(gens, relators, limit=20000):
    """Return (order, trace) for <gens | relators>; gens is a string of lower-case symbols.

    trace(word) gives the coset reached from coset 0, so a word is a consequence of the relators
    exactly when trace(word) == trace("").
    """
    cols = [g for x in gens for g in (x, x.upper())]
    col = {g: i for i, g in enumerate(cols)}
    table, parent, live = [[None] * len(cols)], [0], [True]

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    def define(c, g):
        if len(table) >= limit:
            raise OverflowError("coset limit reached")
        d = len(table)
        table.append([None] * len(cols))
        parent.append(d)
        live.append(True)
        table[c][col[g]] = d
        table[d][col[g.swapcase()]] = c

    def coincidence(a, b):
        queue = [(a, b)]
        while queue:
            a, b = queue.pop()
            a, b = find(a), find(b)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            parent[b], live[b] = a, False
            for g in cols:
                d = table[b][col[g]]
                if d is None:
                    continue
                gi = col[g.swapcase()]
                if table[d][gi] == b:
                    table[d][gi] = None
                e = table[a][col[g]]
                if e is None:
                    table[a][col[g]] = d
                    if table[d][gi] is None:
                        table[d][gi] = a
                    else:
                        queue.append((table[d][gi], a))
                else:
                    queue.append((e, d))
                    if table[d][gi] is None:
                        table[d][gi] = a
        for c in range(len(table)):
            if live[c]:
                for i in range(len(cols)):
                    if table[c][i] is not None:
                        table[c][i] = find(table[c][i])

    def scan_and_fill(c, w):
        f, i, b, j = c, 0, c, len(w) - 1
        while True:
            while i <= j and table[f][col[w[i]]] is not None:
                f = table[f][col[w[i]]]
                i += 1
            if i > j:
                if f != b:
                    coincidence(f, b)
                return
            while j >= i and table[b][col[w[j].swapcase()]] is not None:
                b = table[b][col[w[j].swapcase()]]
                j -= 1
            if j < i:
                coincidence(f, b)
                return
            if i == j:
                table[f][col[w[i]]] = b
                table[b][col[w[i].swapcase()]] = f
                return
            define(f, w[i])

    c = 0
    while c < len(table):
        if live[c]:
            for r in relators:
                if not live[c]:
                    break
                scan_and_fill(c, r)
            for g in cols:
                if not live[c]:
                    break
                if table[c][col[g]] is None:
                    define(c, g)
        c += 1

    def trace(w):
        k = find(0)
        for x in w:
            k = find(table[k][col[x]])
        return k

    return sum(live), trace


def consequence(trace, w):
    return trace(w) == trace("")


# A check of the enumerator itself on presentations whose orders are known independently.
assert enumerate_cosets("ab", ["aaaa", "bb", "baba"])[0] == 8
assert enumerate_cosets("ab", ["aa", "bbb", "ababababab"])[0] == 60
assert enumerate_cosets("ab", ["aa", "bb", "ab" * 7])[0] == 14
assert enumerate_cosets("abc", ["aa", "bb", "cc", "abAB", "acAC", "bcBC"])[0] == 8

S3n = 3
s_img, t_img = P([[1, 2]], 3), P([[2, 3]], 3)
S3 = closure([s_img, t_img], 3)
e3 = tuple(range(3))

# --- grp.free.pair-z-squared-and-s3-as-quotients -------------------------------------------
c = "abAB"
assert (sigma("a", c), sigma("b", c)) == (0, 0)
assert red(c + conj("b", c)) == "abbABB"              # c (b c b^-1) = a b^2 a^-1 b^-2
assert red(conj("A", c, -1)) == "AbaB"                # a^-1 c^-1 a = a^-1 b a b^-1
assert (sigma("a", "abaBAB"), sigma("b", "abaBAB")) == (1, -1)
img = {"s": s_img, "t": t_img}
assert pval("st", img, 3) == P([[1, 2, 3]], 3) and pval("ts", img, 3) == P([[1, 3, 2]], 3)
assert all(pval(r, img, 3) == e3 for r in ("ss", "tt", "ststst"))
assert red(conj("t", "ststst")) == "tststs"            # t (st)^3 t^-1 = (ts)^3
assert pval("stst", img, 3) == P([[1, 3, 2]], 3)
assert pval("stsTST", img, 3) == e3
# the alternating words of length at most 3, with sts = tst, have six different values: all of S_3
alt = ["", "s", "t", "st", "ts", "sts", "tst"]
assert pval("sts", img, 3) == pval("tst", img, 3) == P([[1, 3]], 3)
assert len({pval(w, img, 3) for w in alt}) == 6 == len(S3)
# the alternating words of length at most 3 are exactly the seven listed
assert sorted(w for k in range(4) for w in ("".join(x) for x in product("st", repeat=k))
              if all(w[i] != w[i + 1] for i in range(len(w) - 1))) == sorted(alt)
# pi_2 is onto: (1 2), (2 3), (1 2 3), its square (1 3 2), (1 3) and e are all six elements
onto = [s_img, t_img, pval("st", img, 3), pval("stst", img, 3), pval("sts", img, 3), e3]
assert pval("stst", img, 3) == P([[1, 3, 2]], 3) and set(onto) == set(S3) and len(set(onto)) == 6
order, tr = enumerate_cosets("st", ["ss", "tt", "ststst"])
assert order == 6
for k in range(7):                                    # kernel of pi_2 = normal closure, on all short words
    for w in product("sStT", repeat=k):
        w = "".join(w)
        assert consequence(tr, w) == (pval(w, img, 3) == e3)
done("grp.free.pair-z-squared-and-s3-as-quotients")

# --- grp.free.eg-what-a-presentation-cannot-say --------------------------------------------
assert enumerate_cosets("a", ["a" * 6])[0] == 6
assert [d for d in range(1, 7) if 6 % d == 0] == [1, 2, 3, 6]
# the trivial group satisfies every relator: every word has value e when every symbol is sent to e
for rels in (["a" * 6], ["ss", "tt", "ststst"], ["abABB", "baBAA"]):
    assert all(pval(r, {x: (0,) for x in "abst"}, 1) == (0,) for r in rels)
done("grp.free.eg-what-a-presentation-cannot-say")

# --- grp.free.eg-reading-presentations ------------------------------------------------------
for n in range(1, 13):
    assert enumerate_cosets("a", ["a" * n])[0] == n
# [a^2, b] and [a, b^2] are products of conjugates of c = [a, b]
assert red(conj("a", c) + c) == "aabAAB"
assert red(c + conj("b", c)) == "abbABB"
done("grp.free.eg-reading-presentations")

# --- grp.free.eg-certifying-consequences ----------------------------------------------------
A = "tst"
w = "tstSTS"
cert = [conj(A, "ss", -1), conj(A + "s", "tt", -1), conj(A + "st", "ss", -1), conj("t", "ststst")]
assert red("".join(cert)) == red(w) == w
assert red(A + "s" + "ts") == "tststs" and red(conj("t", "ststst")) == "tststs"
# parity: every relator and every inverse pair has even length, and s t s t s has odd length
assert all(len(r) % 2 == 0 for r in ("ss", "tt", "ststst")) and len("ststs") % 2 == 1
assert pval("ststs", img, 3) == P([[2, 3]], 3) != e3
done("grp.free.eg-certifying-consequences")

# --- grp.free.eg-table-presentations-of-c3-and-v4 --------------------------------------------
# C_3: symbols x_0, x_1, x_2 encoded as p, q, r (x_i stands for g^i)
sym3 = "pqr"
table3 = [sym3[i] + sym3[j] + sym3[(i + j) % 3].upper() for i in range(3) for j in range(3)]
assert len(table3) == 9 and len(set(table3)) == 9
cyc = {sym3[i]: i for i in range(3)}
assert all((cyc[r[0]] + cyc[r[1]] - cyc[r[2].lower()]) % 3 == 0 for r in table3)
order, tr3 = enumerate_cosets(sym3, table3)
assert order == 3
short3 = ["p", "qqR", "qqq"]
assert enumerate_cosets(sym3, short3)[0] == 3
_, trs3 = enumerate_cosets(sym3, short3)
assert all(consequence(tr3, r) for r in short3) and all(consequence(trs3, r) for r in table3)
assert consequence(tr3, "p") and consequence(tr3, "qqR") and consequence(tr3, "qqq")
# V_4 = {e, u, v, w = uv} as pairs mod 2; symbols x_e, x_u, x_v, x_w encoded as e, u, v, w
v4 = {"e": (0, 0), "u": (1, 0), "v": (0, 1), "w": (1, 1)}
name = {val: k for k, val in v4.items()}
table4 = [g + h + name[((v4[g][0] + v4[h][0]) % 2, (v4[g][1] + v4[h][1]) % 2)].upper() for g in v4 for h in v4]
assert len(table4) == 16
order, tr4 = enumerate_cosets("euvw", table4)
assert order == 4
short4 = ["e", "uu", "vv", "uvUV", "uvW"]
_, trs4 = enumerate_cosets("euvw", short4)
assert enumerate_cosets("euvw", short4)[0] == 4
assert all(consequence(tr4, r) for r in short4) and all(consequence(trs4, r) for r in table4)
done("grp.free.eg-table-presentations-of-c3-and-v4")

# --- grp.free.eg-maps-onto-z-by-linear-algebra -----------------------------------------------
r = "aabbb"
assert (sigma("a", r), sigma("b", r)) == (2, 3)
p, q = 3, -2
assert 2 * p + 3 * q == 0 and gcd(abs(p), abs(q)) == 1
r1, r2 = "abc", "aaB"
assert [sigma(x, r1) for x in "abc"] == [1, 1, 1] and [sigma(x, r2) for x in "abc"] == [2, -1, 0]
sol = (1, 2, -3)
assert sum(s * v for s, v in zip([1, 1, 1], sol)) == 0 and sum(s * v for s, v in zip([2, -1, 0], sol)) == 0
assert gcd(gcd(1, 2), 3) == 1
done("grp.free.eg-maps-onto-z-by-linear-algebra")

# --- grp.free.eg-normal-closure-of-a-in-f2 ---------------------------------------------------
for n in range(-4, 5):
    word = ("b" * n if n >= 0 else "B" * (-n)) + "a" + ("B" * n if n >= 0 else "b" * (-n))
    assert red(word) == word and sigma("b", word) == 0 and sigma("a", word) == 1
done("grp.free.eg-normal-closure-of-a-in-f2")


# --- affine maps u -> m u + k of Q, as pairs (m, k); the product f g means "g first" -----------
def amul(f, g):
    return (f[0] * g[0], f[0] * g[1] + f[1])


def ainv(f):
    return (Fraction(1) / f[0], -f[1] / f[0])


aid = (Fraction(1), Fraction(0))
tau = (Fraction(1), Fraction(1))      # u -> u + 1
delta = (Fraction(2), Fraction(0))    # u -> 2u


def apow(f, k):
    out = aid
    for _ in range(abs(k)):
        out = amul(out, f if k > 0 else ainv(f))
    return out


# --- grp.free.eg-stated-without-proof ---------------------------------------------------------
# lesson 02 names delta and tau as a and b: a b a^-1 = b^2 holds
assert amul(amul(delta, tau), ainv(delta)) == apow(tau, 2)
done("grp.free.eg-stated-without-proof")

# --- grp.free.false-subgroup-generated-by-relators-is-normal -----------------------------------
w = "baB"
assert red(w) == w and set(w) != {"a"} and all(red(w) != ("a" * k if k >= 0 else "A" * -k) for k in range(-5, 6))
done("grp.free.false-subgroup-generated-by-relators-is-normal")

# --- grp.free.false-normal-closure-finitely-generated -------------------------------------------
for j in range(0, 5):
    for m in range(-3, 4):
        g = amul(amul(apow(delta, -j), apow(tau, m)), apow(delta, j))
        assert g == (1, Fraction(m, 2 ** j))           # translation by m / 2^j
done("grp.free.false-normal-closure-finitely-generated")

# --- grp.free.false-number-of-relators-decides-finiteness ---------------------------------------
neg = (Fraction(-1), Fraction(0))          # x -> -x
refl = (Fraction(-1), Fraction(1))         # x -> 1 - x
assert amul(neg, neg) == aid and amul(refl, refl) == aid
assert amul(neg, refl) == (1, -1)          # x -> x - 1
assert all(apow(amul(neg, refl), k) != aid for k in range(1, 50))
assert red(conj("a", c) + c) == "aabAAB" and red(c + conj("b", c)) == "abbABB"
done("grp.free.false-number-of-relators-decides-finiteness")

# --- grp.free.false-isomorphic-presentations-have-equal-normal-closures --------------------------
assert sigma("a", "a") == 1 and sigma("b", "a") == 0 and sigma("a", "b") == 0
done("grp.free.false-isomorphic-presentations-have-equal-normal-closures")

# --- x.grp.free.presentations.01 ----------------------------------------------------------------
words = {"a": "bABa", "b": "aabABA", "c": "abaBAB", "d": "bbABBaa", "e": "aBAbabAB"}
verdict = {k: (sigma("a", w), sigma("b", w)) == (0, 0) for k, w in words.items()}
assert verdict == {"a": True, "b": True, "c": False, "d": False, "e": True}
assert red(conj("A", c)) == words["a"]
assert red(conj("a", c)) == words["b"]
assert red(conj("B", c, -1) + c) == words["e"]
done("x.grp.free.presentations.01")

# --- x.grp.free.presentations.02 ----------------------------------------------------------------
w = "sTsTsT"
cert = [conj("s", "tt", -1), conj("sts", "tt", -1), conj("ststs", "tt", -1), "ststst"]
assert red("".join(cert)) == w
assert pval(w, img, 3) == e3
done("x.grp.free.presentations.02")

# --- x.grp.free.presentations.05 ----------------------------------------------------------------
assert enumerate_cosets("ab", ["abABB", "baBAA"])[0] == 1
# (b) in the one-relator group: a -> (u -> 2u), b -> (u -> u + 1) satisfies a b a^-1 b^-2
assert amul(amul(amul(delta, tau), ainv(delta)), apow(tau, -2)) == aid and tau != aid
assert (sigma("a", "abABB"), sigma("b", "abABB")) == (0, -1)
done("x.grp.free.presentations.05")

# --- x.grp.free.presentations.06 ----------------------------------------------------------------
assert enumerate_cosets("ab", ["aabbb", "aaabb"])[0] == 5
assert 2 * 2 - 3 * 3 == -5
assert (2 * 1 + 3 * 1) % 5 == 0 and (3 * 1 + 2 * 1) % 5 == 0
assert [(p, q) for p in range(-20, 21) for q in range(-20, 21) if 2 * p + 3 * q == 0 and 3 * p + 2 * q == 0] == [(0, 0)]
_, tr6 = enumerate_cosets("ab", ["aabbb", "aaabb"])
assert consequence(tr6, "aB") and consequence(tr6, "aaaaa")
done("x.grp.free.presentations.06")

# --- x.grp.free.presentations.09 ----------------------------------------------------------------
sym4 = "pqrs"   # x_0, x_1, x_2, x_3 for g^0, g, g^2, g^3
table_c4 = [sym4[i] + sym4[j] + sym4[(i + j) % 4].upper() for i in range(4) for j in range(4)]
assert len(table_c4) == 16
assert all((i + j - (i + j) % 4) in (0, 4) for i in range(4) for j in range(4))
order, trc4 = enumerate_cosets(sym4, table_c4)
assert order == 4
four = ["ppP", "qqR", "qrS", "qsP"]
assert all(r in table_c4 for r in four)
_, trf = enumerate_cosets(sym4, four)
assert enumerate_cosets(sym4, four)[0] == 4 and all(consequence(trf, r) for r in table_c4)
for wd in ("p", "rQQ", "sQQQ", "qqqq"):
    assert consequence(trc4, wd)
done("x.grp.free.presentations.09")

# --- x.grp.free.presentations.13 ----------------------------------------------------------------
assert enumerate_cosets("ab", ["a", "bb"])[0] == 2
gens13 = ["a", "baB", "bb"]
assert all(sigma("b", g) % 2 == 0 for g in gens13)
# Schreier generators for the transversal {e, b}: t s rep(ts)^-1
rep = lambda wd: "" if sigma("b", wd) % 2 == 0 else "b"
sch = [red(t + s + inv(rep(t + s))) for t in ("", "b") for s in ("a", "b")]
assert sch == ["a", "", "baB", "bb"]
done("x.grp.free.presentations.13")

# --- x.grp.free.presentations.14 ----------------------------------------------------------------
def mmul(x, y):
    return ((x[0][0] * y[0][0] + x[0][1] * y[1][0], x[0][0] * y[0][1] + x[0][1] * y[1][1]),
            (x[1][0] * y[0][0] + x[1][1] * y[1][0], x[1][0] * y[0][1] + x[1][1] * y[1][1]))


I2 = ((1, 0), (0, 1))
ma, mb = ((0, -1), (1, -1)), ((0, 1), (-1, -1))
assert mmul(ma, mmul(ma, ma)) == I2 and mmul(mb, mmul(mb, mb)) == I2 and ma != I2 and mb != I2
mab = mmul(ma, mb)
assert mab == ((1, 1), (1, 2))
x = mab
for k in range(1, 30):
    y = mmul(x, mab)
    assert min(min(row) for row in x) > 0 and y[1][1] > x[1][1] and x != I2
    x = y
assert enumerate_cosets("ab", ["aB", "aab"])[0] == 3
assert (1 - 1) % 3 == 0 and (2 + 1) % 3 == 0
done("x.grp.free.presentations.14")

# --- x.grp.free.presentations.15 ----------------------------------------------------------------
a15, b15 = P([[1, 2]], 3), P([[1, 2, 3]], 3)
im15 = {"a": a15, "b": b15}
assert pval("aa", im15, 3) == e3 and pval("abABB", im15, 3) == e3
assert pval("abA", im15, 3) == P([[1, 3, 2]], 3) == pval("bb", im15, 3)
assert closure([a15, b15], 3) == S3
assert enumerate_cosets("ab", ["aa", "abABB"])[0] == 6
_, tr15 = enumerate_cosets("ab", ["aa", "abABB"])
assert consequence(tr15, "bbb")
nf = [("b" * i) + ("a" * j) for i in range(3) for j in range(2)]
assert len({pval(wd, im15, 3) for wd in nf}) == 6
for k in range(7):                                    # kernel of theta = normal closure, on all short words
    for wd in product("aAbB", repeat=k):
        wd = "".join(wd)
        assert consequence(tr15, wd) == (pval(wd, im15, 3) == e3)
done("x.grp.free.presentations.15")

# --- x.grp.free.presentations.16 (instances only) -----------------------------------------------
def bezout(m, n):
    if n == 0:
        return (1 if m > 0 else -1), 0
    u, v = bezout(n, m % n)
    return v, u - (m // n) * v


for m in range(-6, 7):
    for n in range(-6, 7):
        if (m, n) == (0, 0):
            continue
        d = gcd(abs(m), abs(n))
        mp, np_ = m // d, n // d
        u, v = bezout(mp, np_)
        assert u * mp + v * np_ == 1
        phi = lambda p, q: ((p * u + q * v) % d, q * mp - p * np_)
        assert phi(m, n) == (0, 0)
        box = [(p, q) for p in range(-8, 9) for q in range(-8, 9)]
        kernel = [(p, q) for (p, q) in box if phi(p, q) == (0, 0)]
        assert all(p * n == q * m and (p % m == 0 if m else q % n == 0) for (p, q) in kernel)
        # onto: alpha f1 + beta f2 is sent to (alpha mod d, beta)
        for alpha in range(-3, 4):
            for beta in range(-3, 4):
                p, q = alpha * mp - beta * v, alpha * np_ + beta * u
                assert phi(p, q) == (alpha % d, beta)
# the data of (b): explicit bases (f1, f2) of Z^2 with (m, n) = d f1, and the quotients
for (m, n, f1, f2, d) in ((2, 3, (2, 3), (1, 1), 1), (2, 4, (1, 2), (0, 1), 2), (6, 9, (2, 3), (1, 1), 3)):
    assert abs(f1[0] * f2[1] - f1[1] * f2[0]) == 1 and (m, n) == (d * f1[0], d * f1[1])
# <a, b | a^2 b^3> maps onto S_3 with a -> (1 2), b -> (1 2 3): its abelianisation is Z, it is not abelian
assert pval("aabbb", im15, 3) == e3 and closure([a15, b15], 3) == S3
done("x.grp.free.presentations.16 (instances only)")
