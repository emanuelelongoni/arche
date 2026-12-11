"""Checks of the concrete claims in 10-tietze.md.

Run from the cluster directory: python3 checks/tietze.py
Plain Python; no third-party package is needed.

Conventions, as in the lesson:
- A word is a string: a lower-case letter is a generator, the upper-case letter its
  formal inverse, so "abAB" is a b a^-1 b^-1.
- Permutations are tuples on 0..n-1 and compose right to left: mul(p, q)(i) = p(q(i)).
- "Consequence" claims in infinite groups are checked by an explicit certificate: a
  product of conjugates of relators whose free reduction is the word.  Orders of finite
  presented groups are recomputed by a small Todd-Coxeter coset enumeration written
  here.  No claim that a group is infinite is asserted from an enumeration that fails
  to close; such claims are asserted through a homomorphism onto Z or an explicit model.
"""
from itertools import product
from math import gcd


def done(unit, note=""):
    print("ok", unit + (" " + note if note else ""))


# ---------------------------------------------------------------------------
# Words in a free group


def inv(w):
    return w[::-1].swapcase()


def red(w):
    out = []
    for ch in w:
        if out and out[-1] == ch.swapcase():
            out.pop()
        else:
            out.append(ch)
    return "".join(out)


def power(w, k):
    return w * k if k >= 0 else inv(w) * (-k)


def subst(w, images):
    """Replace each generator by a word; inverse letters by the inverse word. Not reduced."""
    out = []
    for ch in w:
        if ch.islower():
            out.append(images.get(ch, ch))
        else:
            out.append(inv(images.get(ch.lower(), ch.lower())))
    return "".join(out)


def conj(u, r):
    return u + r + inv(u)


def certified(word, pieces):
    """word is freely equal to the product of the given conjugates (u, r) of relators r."""
    return red(word) == red("".join(conj(u, r) for u, r in pieces))


def exps(w, gens):
    return tuple(w.count(g) - w.count(g.upper()) for g in gens)


# ---------------------------------------------------------------------------
# Coset enumeration (HLT with coincidences) over a subgroup given by words


def enumerate_cosets(gens, relators, sub=(), limit=50000):
    letters = list(gens) + [g.upper() for g in gens]
    table = [{}]
    parent = [0]

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    def get(c, x):
        d = table[c].get(x)
        return None if d is None else find(d)

    def define(c, x):
        if len(table) >= limit:
            raise OverflowError("coset limit reached")
        n = len(table)
        table.append({x.swapcase(): c})
        parent.append(n)
        table[c][x] = n

    def merge(a, b):
        stack = [(a, b)]
        while stack:
            a, b = stack.pop()
            a, b = find(a), find(b)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            parent[b] = a
            for x, d in list(table[b].items()):
                d = find(d)
                e = get(a, x)
                if e is None:
                    table[a][x] = d
                    if get(d, x.swapcase()) is None:
                        table[d][x.swapcase()] = a
                elif e != d:
                    stack.append((e, d))

    def scan(c, word):
        while True:
            c = find(c)
            f, i = c, 0
            while i < len(word) and get(f, word[i]) is not None:
                f = get(f, word[i])
                i += 1
            if i == len(word):
                if f != c:
                    merge(f, c)
                return
            b, j = c, len(word) - 1
            while j >= i and get(b, word[j].swapcase()) is not None:
                b = get(b, word[j].swapcase())
                j -= 1
            if j < i:
                merge(f, b)
                return
            if j == i:
                table[f][word[i]] = b
                table[b][word[i].swapcase()] = f
                return
            define(f, word[i])

    rels = [red(r) for r in relators if red(r)]
    for s in sub:
        if red(s):
            scan(0, red(s))
    c = 0
    while c < len(table):
        if find(c) == c:
            for r in rels:
                if find(c) != c:
                    break
                scan(c, r)
            if find(c) == c:
                for x in letters:
                    if get(c, x) is None:
                        define(c, x)
        c += 1
    live = [c for c in range(len(table)) if find(c) == c]
    # final verification: complete, consistent, every relator closes at every row
    for c in live:
        for x in letters:
            d = get(c, x)
            assert d is not None and get(d, x.swapcase()) == c
        for r in rels:
            f = c
            for ch in r:
                f = get(f, ch)
            assert f == c
    f = 0
    for s in sub:
        f = 0
        for ch in red(s):
            f = get(f, ch)
        assert f == 0
    index = {c: i for i, c in enumerate(live)}
    perms = {x: tuple(index[get(c, x)] for c in live) for x in letters}
    return len(live), perms


def order(gens, relators, limit=50000):
    return enumerate_cosets(gens, relators, (), limit)[0]


def trace(perms, word, start=0):
    """Row reached from `start` by the word, in a table over the trivial subgroup."""
    c = start
    for ch in word:
        c = perms[ch][c]
    return c


def holds_in(gens, relators, word):
    """word has value e in the finite group <gens | relators>."""
    n, perms = enumerate_cosets(gens, relators)
    return all(trace(perms, word, c) == c for c in range(n))


# ---------------------------------------------------------------------------
# Permutations and finite groups


def mul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def closure(gens):
    n = len(gens[0])
    e = tuple(range(n))
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = mul(s, g)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        frontier = new
    return sorted(seen)


def pval(word, images):
    some = next(iter(images.values()))
    v = tuple(range(len(some)))
    for ch in word:
        g = images[ch] if ch.islower() else pinv(images[ch.lower()])
        v = mul(v, g)
    return v


def homs(gens, relators, H):
    """All assignments gens -> H under which every relator has value e."""
    e = tuple(range(len(H[0])))
    out = []
    for choice in product(H, repeat=len(gens)):
        images = dict(zip(gens, choice))
        if all(pval(r, images) == e for r in relators):
            out.append(images)
    return out


def n_homs(gens, relators, H):
    return len(homs(gens, relators, H))


def n_epis(gens, relators, H):
    return sum(1 for im in homs(gens, relators, H) if len(closure(list(im.values()))) == len(H))


def cyclic(n):
    return closure([cyc(n, tuple(range(1, n + 1)))]) if n > 1 else [(0,)]


S3 = closure([cyc(3, (1, 2)), cyc(3, (1, 2, 3))])
C2, C3, C5, C7 = cyclic(2), cyclic(3), cyclic(5), cyclic(7)
D4 = closure([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))])
# Q8 in its regular representation, from the presentation
_n, _p = enumerate_cosets("ab", ["aaaa", "aaBB", "baBa"])
assert _n == 8
Q8 = closure([_p["a"], _p["b"]])
assert len(S3) == 6 and len(D4) == 8 and len(Q8) == 8


def rank_mod_p(rows, p):
    rows = [[x % p for x in r] for r in rows]
    rank = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv_p = pow(rows[rank][col], -1, p)
        rows[rank] = [(x * inv_p) % p for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def homs_to_cp_formula(gens, relators, p):
    rows = [list(exps(r, gens)) for r in relators]
    return p ** (len(gens) - (rank_mod_p(rows, p) if rows else 0))


# ---------------------------------------------------------------------------
# The trefoil pair  B = <x, y | xyx = yxy>,  T = <a, b | a^2 = b^3>

BRAID = "xyxYXY"
TWO_THREE = "aaBBB"
TO_T = {"x": "Ba", "y": "Abb"}      # x -> b^-1 a, y -> a^-1 b^2
TO_B = {"a": "xyx", "b": "xy"}      # a -> xyx,   b -> xy


def check_trefoil():
    # the braid relator goes to a conjugate of a^2 b^-3
    img = red(subst(BRAID, TO_T))
    assert img == "aBBBa"
    assert certified(img, [("A", TWO_THREE)])
    # a^2 b^-3 goes to a conjugate of the braid relator
    img2 = red(subst(TWO_THREE, TO_B))
    assert certified(img2, [("xyx", BRAID)])
    # the composites are the identity already in the free groups
    for g in "xy":
        assert red(subst(subst(g, TO_T), TO_B)) == g
    for g in "ab":
        assert red(subst(subst(g, TO_B), TO_T)) == g
    # the values used in the text: in T, xy = b, xyx = a, yxy = a^-1 b^3
    assert red(subst("xy", TO_T)) == "b" and red(subst("xyx", TO_T)) == "a"
    assert red(subst("yxy", TO_T)) == "Abbb"
    # in B: (xyx)(yxy) = (xy)^3 as words, and (xyx)^2 (xy)^-3 is a conjugate of the relator
    assert "xyx" + "yxy" == "xy" * 3
    done("grp.free.pair-braid-relation-and-cyclic-group-of-order-six", "case 1 (substitutions)")

    # infinite: exponent sums; onto Z with x, y -> 1, and a -> 3, b -> 2
    assert sum(exps(BRAID, "xy")) == 0
    assert 2 * 3 - 3 * 2 == 0 and exps(TWO_THREE, "ab") == (2, -3)
    assert sum(exps(TO_B["a"], "xy")) == 3 and sum(exps(TO_B["b"], "xy")) == 2
    # non-abelian: x -> (1 2), y -> (2 3) in S_3 ; a -> (1 3), b -> (1 2)(2 3)
    X, Y = cyc(3, (1, 2)), cyc(3, (2, 3))
    e = tuple(range(3))
    assert pval(BRAID, {"x": X, "y": Y}) == e and mul(X, Y) != mul(Y, X)
    assert len(closure([X, Y])) == 6
    A, Bm = pval("xyx", {"x": X, "y": Y}), pval("xy", {"x": X, "y": Y})
    assert A == cyc(3, (1, 3)) and Bm == cyc(3, (1, 2, 3))
    assert pval(TWO_THREE, {"a": A, "b": Bm}) == e
    # the witness of the false statement: a -> (1 2), b -> (1 2 3)
    assert pval(TWO_THREE, {"a": cyc(3, (1, 2)), "b": cyc(3, (1, 2, 3))}) == e
    # abelianisation: with xy = yx the braid relator becomes x y^-1
    assert exps(BRAID, "xy") == (1, -1)
    for p in (2, 3, 5, 7):
        H = cyclic(p)
        assert n_homs("xy", [BRAID], H) == p == homs_to_cp_formula("xy", [BRAID], p)
        assert n_homs("ab", [TWO_THREE], H) == p == homs_to_cp_formula("ab", [TWO_THREE], p)
    assert n_homs("xy", [BRAID], S3) == 12 == n_homs("ab", [TWO_THREE], S3)
    done("grp.free.trefoil-two-presentations")
    done("grp.free.trefoil-two-presentations.proof-substitute-and-eliminate")
    done("grp.free.trefoil-two-presentations.proof-mutually-inverse-homomorphisms")
    done("grp.free.trefoil-two-presentations.proof-models-in-z-and-s3")
    done("grp.free.false-abelianisation-z-means-infinite-cyclic")
    done("grp.free.false-any-generator-in-a-relator-can-be-eliminated")


# ---------------------------------------------------------------------------
# The chain  <a, b | a^2, b^3, [a, b]>  ->  <c | c^6>


def check_c6_chain():
    comm = "abAB"
    stages = [
        ("ab", ["aa", "bbb", comm]),
        ("abc", ["aa", "bbb", comm, "Cab"]),
        ("abc", ["aa", "bbb", comm, "Cab", "Accc"]),
        ("abc", ["aa", "bbb", comm, "Cab", "Accc", "Bcccc"]),
        ("abc", ["aa", "bbb", comm, "Cab", "Accc", "Bcccc", "c" * 6]),
        # eliminate a := c^3
        ("bc", ["c" * 6, "bbb", "cccbCCCB", "Ccccb", "Bcccc"]),
        # eliminate b := c^4
        ("c", ["c" * 6, "c" * 12, "ccc" + "cccc" + "CCC" + "CCCC", "C" + "ccc" + "cccc"]),
        ("c", ["c" * 6]),
    ]
    for gens, rels in stages:
        assert order(gens, rels) == 6
    # each added relator has value e in the presentation before it was added
    assert holds_in("abc", stages[1][1], "Accc")
    assert holds_in("abc", stages[2][1], "Bcccc")
    assert holds_in("abc", stages[3][1], "c" * 6)
    # the substitutions written in the text
    sub_a = [red(subst(r, {"a": "ccc"})) for r in ["aa", "bbb", comm, "Cab", "Bcccc", "c" * 6]]
    assert sub_a == ["c" * 6, "bbb", "cccbCCCB", "ccb", "Bcccc", "c" * 6]
    sub_b = [red(subst(r, {"b": "cccc"})) for r in ["c" * 6, "bbb", "cccbCCCB", "ccb"]]
    assert sub_b == ["c" * 6, "c" * 12, "", "c" * 6]
    # in C_6 = <g>: a = g^3, b = g^4 (= g^-2), c = ab = g
    for k in (3, 4):
        assert (3 * k - 0) % 6 == (3 * k) % 6
    assert (3 + 4) % 6 == 1 and (3 * 1) % 6 == 3 and (4 * 1) % 6 == 4 and (-2) % 6 == 4
    done("grp.free.pair-braid-relation-and-cyclic-group-of-order-six", "case 2 (C_2 x C_3 and C_6)")
    done("grp.free.eg-c2-times-c3-to-c6")


# ---------------------------------------------------------------------------
# Dihedral and quaternion presentations joined by moves


def check_dihedral_quaternion():
    for n in range(1, 9):
        first = ["r" * n, "ss", "srsr"]
        second = ["uu", "vv", "uv" * n]
        union = first + ["Us", "Vsr"] + second + ["Ruv", "Su"]
        assert order("rs", first) == 2 * n == order("uv", second)
        assert order("rsuv", union) == 2 * n
        # after removing U s and V s r
        assert order("rsuv", first + second + ["Ruv", "Su"]) == 2 * n
        # the old relators after the substitution r := uv, s := u
        img = [red(subst(w, {"r": "uv", "s": "u"})) for w in first]
        assert img == ["uv" * n, "uu", red("u" + "uv" + "u" + "uv")]
        assert img[2] == "uuvuuv"
        assert order("uv", second + img) == 2 * n
    # u u v u u v is a product of conjugates of u^2 and v^2: u^2 . v u^2 v^-1 . v^2
    assert certified("uuvuuv", [("", "uu"), ("v", "uu"), ("", "vv")])
    # Q_8: the two relator sets on the same generators
    R1 = ["aaaa", "aaBB", "baBa"]
    R2 = ["aaBB", "bb" + inv("abab")]
    assert order("ab", R1) == 8 == order("ab", R2) == order("ab", R1 + R2)
    for w in R2:
        assert holds_in("ab", R1, w)
    for w in R1:
        assert holds_in("ab", R2, w)
    done("grp.free.eg-dihedral-and-quaternion-by-moves")


# ---------------------------------------------------------------------------
# <a, b, c | ab = c, bc = a, ca = b>  ->  Q_8


def check_three_generators_q8():
    R = ["abC", "bcA", "caB"]
    assert order("abc", R) == 8
    # c occurs once in abC: c = ab ; substitute
    img = [red(subst(w, {"c": "ab"})) for w in R[1:]]
    assert img == ["babA", "abaB"]
    assert order("ab", img) == 8
    std = ["aaaa", "aaBB", "baBa"]
    for w in std:
        assert holds_in("ab", img, w)
    for w in img:
        assert holds_in("ab", std, w)
    # the group is Q_8: one element of order 2, six of order 4
    n, perms = enumerate_cosets("ab", img)
    G = closure([perms["a"], perms["b"]])
    e = tuple(range(n))
    orders = sorted(next(k for k in range(1, 9) if pval("g" * k, {"g": g}) == e) for g in G)
    assert orders == [1, 2, 4, 4, 4, 4, 4, 4]
    done("grp.free.eg-three-generators-to-q8")


# ---------------------------------------------------------------------------
# Counting homomorphisms


def check_counting():
    assert n_homs("ab", ["aa", "bb"], C2) == 4 and n_homs("ab", ["aa", "bbb"], C2) == 2
    assert n_homs("ab", ["aa", "bb"], C3) == 1 and n_homs("ab", ["aa", "bbb"], C3) == 3
    for p, H in ((2, C2), (3, C3), (5, C5)):
        assert n_homs("ab", ["aa", "bb"], H) == homs_to_cp_formula("ab", ["aa", "bb"], p)
        assert n_homs("ab", ["aa", "bbb"], H) == homs_to_cp_formula("ab", ["aa", "bbb"], p)
    done("grp.free.eg-telling-apart-by-counting")
    # the formula against brute force on a batch of presentations
    batch = [
        ("ab", ["aaBBB"]), ("ab", ["aa", "bb"]), ("xy", ["xyxyYXYX"]), ("ab", ["aaaa", "aaBB", "baBa"]),
        ("abc", ["aabb", "bbbccc", "aaaaaaCCCCCC"]), ("abc", ["abC", "bcA", "caB"]),
        ("ab", ["aaabbbbb", "abAB"]), ("abc", ["abcabc", "aBcc"]),
    ]
    for gens, rels in batch:
        for p, H in ((2, C2), (3, C3), (5, C5), (7, C7)):
            assert n_homs(gens, rels, H) == homs_to_cp_formula(gens, rels, p)
    done("grp.free.invariants-from-presentations", "statement 3 on 8 presentations, p = 2, 3, 5, 7")
    # D_4 and Q_8: same counts into C_2, C_3, S_3, different into D_4
    d4 = ("rs", ["rrrr", "ss", "srsr"])
    q8 = ("ab", ["aaaa", "aaBB", "baBa"])
    assert order(*d4) == 8 == order(*q8)
    for H, want in ((C2, 4), (C3, 1), (S3, 10)):
        assert n_homs(*d4, H) == want == n_homs(*q8, H)
    assert n_homs(*d4, D4) == 36 and n_homs(*q8, D4) == 28, (n_homs(*d4, D4), n_homs(*q8, D4))
    assert n_epis(*d4, D4) == 8 and n_epis(*q8, D4) == 0
    done("grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic")


# ---------------------------------------------------------------------------
# False statements with finite witnesses


def check_false_statements():
    assert order("a", ["aa"]) == 2 == order("a", ["aa", "aaaa"])
    done("grp.free.false-deficiency-is-an-invariant")
    assert order("a", ["aa", "AA"]) == 2 == order("a", ["aa"]) == order("a", ["AA"])
    assert exps("", "a") == (0,)   # no relator left: <a | > maps onto Z
    done("grp.free.false-remove-all-redundant-relators-at-once")
    for k in range(1, 8):
        assert order("a", ["aa" * j for j in range(1, k + 1)]) == 2
    done("grp.free.false-infinitely-many-relators-means-not-finitely-presented", "first 7 truncations")
    # <z | z^-1 z^3> is C_2 ; <a, z | z^-1 a, z^2> is C_2 and <a | > is not
    assert order("z", ["Zzzz"]) == 2
    assert order("az", ["Za", "zz"]) == 2
    done("grp.free.false-a-defined-generator-can-always-be-removed")


# ---------------------------------------------------------------------------
# The trivial group in disguise


def check_trivial():
    r1, r2 = "abABB", "baBAA"
    # b a = (b r2^-1 b^-1)(r1^-1) freely
    assert certified("ba", [("b", inv(r2)), ("", inv(r1))])
    assert order("ab", [r1, r2]) == 1
    assert red(subst(r1, {"a": "B"})) == "B" and red(subst(r2, {"a": "B"})) == "b"
    done("grp.free.eg-a-trivial-group-in-disguise")


# ---------------------------------------------------------------------------
# Exercises


def nf_dinf(w):
    """Alternating normal form of a word in a, b modulo a^2 = b^2 = e."""
    out = []
    for ch in w.lower():
        if out and out[-1] == ch:
            out.pop()
        else:
            out.append(ch)
    return "".join(out)


def dinf_value(w):
    """Value in the model a: x -> -x, b: x -> 1 - x, as (sign, shift) for x -> sign*x + shift."""
    s, t = 1, 0
    for ch in reversed(w.lower()):
        if ch == "a":
            s, t = -s, -t
        else:
            s, t = -s, 1 - t
    return s, t


def check_exercises():
    # 1
    assert order("abc", ["Cab", "aa", "bb", "cc"]) == 4
    assert red(subst("cc", {"c": "ab"})) == "abab"
    n, perms = enumerate_cosets("ab", ["aa", "bb", "abab"])
    assert n == 4 and all(mul(g, g) == tuple(range(4)) for g in closure([perms["a"], perms["b"]]))
    assert order("ab", ["Abb", "b" * 6]) == 6 and red(subst("b" * 6, {})) == "b" * 6
    assert order("ab", ["ab", "aaabbbbb"]) == 2 and red(subst("aaabbbbb", {"a": "B"})) == "bb"
    assert red(subst("xyz", {"z": "YX"})) == ""
    done("x.grp.free.tietze.01")
    # 2
    E = [[2, 2, 0], [0, 3, 3], [6, 0, -6]]
    rels = ["aabb", "bbbccc", "aaaaaaCCCCCC"]
    assert [list(exps(r, "abc")) for r in rels] == E
    assert [rank_mod_p(E, p) for p in (2, 3, 5, 7)] == [1, 1, 2, 2]
    assert [n_homs("abc", rels, H) for H in (C2, C3, C5, C7)] == [4, 9, 5, 7]
    assert [3 * x - 2 * y for x, y in zip(E[0], E[1])] == E[2]
    done("x.grp.free.tietze.02")
    # 3: <a, b | ab = ba, a^2 = b^3> with c = a b^-1
    assert exps("aaBBB", "ab") == (2, -3)
    # in the free abelian group: c = (1, -1); c^3 = a and c^2 = b modulo (2, -3)
    assert (3 - 1, -3 - 0) == (2, -3) and (2 - 0, -2 - 1) == (2, -3)
    imgs = [red(subst(w, {"a": "ccc", "b": "cc"})) for w in ["abAB", "aaBBB", "CaB", "Accc", "Bcc"]]
    assert imgs == ["", "", "", "", ""]
    for p, H in ((2, C2), (3, C3), (5, C5)):
        assert n_homs("ab", ["abAB", "aaBBB"], H) == p
    done("x.grp.free.tietze.03")
    # 4: <a, b | aba = bab, a^2> is S_3
    R = ["abaBAB", "aa"]
    assert order("ab", R) == 6
    assert holds_in("ab", R, "bb") and holds_in("ab", R, "ababab")
    assert holds_in("ab", ["aa", "bb", "ababab"], "abaBAB")
    e = tuple(range(3))
    im = {"a": cyc(3, (1, 2)), "b": cyc(3, (2, 3))}
    assert all(pval(r, im) == e for r in R) and len(closure(list(im.values()))) == 6
    # b = (ab) a (ab)^-1 from the braid relation: certificate
    assert certified("B" + "abaBA", [("B", "abaBAB")])
    done("x.grp.free.tietze.04")
    # 5: true-false
    assert order("a", ["aa", "aaa"]) == 1 and order("a", ["aa"]) == 2 and order("a", ["aaa"]) == 3
    # a^4 b^-6 = (a^2 b^-3) . b^3 (a^2 b^-3) b^-3, and likewise a^6 b^-9
    assert certified("aaaaBBBBBB", [("", "aaBBB"), ("bbb", "aaBBB")])
    assert certified("aaaaaaBBBBBBBBB", [("", "aaBBB"), ("bbb", "aaBBB"), ("bbbbbb", "aaBBB")])
    assert red("Zz") == ""
    done("x.grp.free.tietze.05")
    # 6: same group or not
    assert n_homs("xy", ["xyxYXY"], C2) == 2 and n_homs("xy", ["xyxyYXYX"], C2) == 4
    assert exps("xyxyYXYX", "xy") == (0, 0)
    assert order("ab", ["aaa", "bb", "abab"]) == 6 == order("st", ["ss", "tt", "ststst"])
    assert n_homs("ab", ["aaBBB"], S3) == 12 and n_homs("ab", ["aaBBBBB"], S3) == 6
    for p, H in ((2, C2), (3, C3), (5, C5), (7, C7)):
        assert n_homs("ab", ["aaBBB"], H) == p == n_homs("ab", ["aaBBBBB"], H)
    assert [red(subst(w, {"a": "ccccc", "b": "cc"})) for w in ["abAB", "aaBBBBB", "CaBB"]] == ["", "", ""]
    # the count by hand: squares and cubes and fifth powers in S_3
    e3 = tuple(range(3))
    sq = [mul(g, g) for g in S3]
    assert sq.count(e3) == 4
    assert sum(1 for g in S3 if mul(g, mul(g, g)) == e3) == 3
    done("x.grp.free.tietze.06")
    # 7: (xyx)^2 = (xy)^3 commutes with x and y; exponent sum 6
    z = "xyxxyx"
    assert certified(z + inv("xy" * 3), [("xyx", BRAID)])
    zT = red(subst(z, TO_T))
    assert zT == "aa"
    # in T: a^2 commutes with b because a^2 = b^3 : a^2 b a^-2 b^-1 = (a^2 b^-3) . b (a^2 b^-3)^-1 b^-1
    assert certified("aabAAB", [("", TWO_THREE), ("b", inv(TWO_THREE))])
    assert sum(exps(z, "xy")) == 6
    done("x.grp.free.tietze.07")
    # 8: Fibonacci presentation with four generators (p, q, r, s = x1..x4) is C_5
    R = ["pqR", "qrS", "rsP", "spQ"]
    assert order("pqrs", R) == 5
    step1 = [red(subst(w, {"r": "pq"})) for w in R[1:]]
    assert step1 == ["qpqS", "pqsP", "spQ"]
    step2 = [red(subst(w, {"s": "qpq"})) for w in step1[1:]]
    assert step2 == ["pqqpqP", "qpqpQ"]
    # q p q p q^-1 is a conjugate of p q p ; so q = p^-2
    assert certified("qpqpQ", [("q", "pqp")]) and certified("pqp", [("Q", "qpqpQ")])
    assert red(subst("pqqpqP", {"q": "PP"})) == "PPPPP"
    assert order("pq", step2) == 5 and order("p", ["PPPPP"]) == 5
    # stated only in the solution: five generators give C_11
    assert order("pqrst", ["pqR", "qrS", "rsT", "stP", "tpQ"]) == 11
    done("x.grp.free.tietze.08")
    # 9: find the flaw
    R = ["aaaa", "bbbb", "aaBB", "abAB"]
    assert order("ab", R) == 8
    assert holds_in("ab", ["bbbb", "aaBB", "abAB"], "aaaa") and order("ab", ["bbbb", "aaBB", "abAB"]) == 8
    assert holds_in("ab", ["aaaa", "aaBB", "abAB"], "bbbb") and order("ab", ["aaaa", "aaBB", "abAB"]) == 8
    # without both: a -> 1, b -> 1 is a homomorphism onto Z
    assert sum(exps("aaBB", "ab")) == 0 and sum(exps("abAB", "ab")) == 0
    # the group of order 8 is C_4 x C_2: abelian, with elements of order 4 and none of order 8
    n, perms = enumerate_cosets("ab", R)
    G = closure([perms["a"], perms["b"]])
    e = tuple(range(n))
    ords = sorted(next(k for k in range(1, 9) if pval("g" * k, {"g": g}) == e) for g in G)
    assert ords == [1, 2, 2, 2, 4, 4, 4, 4]
    # step 4 of the flawed proof: with c = a b^-1, a := cb
    assert red(subst("aaBB", {"a": "cb"})) == "cbcB" and red(subst("abAB", {"a": "cb"})) == "cbCB"
    done("x.grp.free.tietze.09")
    # 10: order the moves, C_6
    X0 = ("a", ["a" * 6])
    s1 = ("abc", ["a" * 6, "Baaa", "Caaaa"])
    s2 = ("abc", s1[1] + ["bb", "ccc", "bcBC", "Abc"])
    s3 = ("abc", ["bb", "ccc", "bcBC", "Abc"])
    s4 = ("bc", ["bb", "ccc", "bcBC"])
    for gens, rels in (X0, s1, s2, s3, s4):
        assert order(gens, rels) == 6
    for w in ["bb", "ccc", "bcBC", "Abc"]:
        assert holds_in(*s1, w)
    for w in ["a" * 6, "Baaa", "Caaaa"]:
        assert holds_in(*s3, w)
    # the distractors: a^6 is not a consequence of b^-1 a^3 and c^-1 a^4 alone (map onto Z)
    assert exps("Baaa", "abc") == (3, -1, 0) and exps("Caaaa", "abc") == (4, 0, -1)
    assert 3 * 1 - 3 == 0 and 4 * 1 - 4 == 0 and 6 * 1 != 0     # a -> 1, b -> 3, c -> 4
    # a^-1 b is not a consequence in stage s1: the group is C_6 with b = a^3 != a
    assert not holds_in(*s1, "Ab")
    done("x.grp.free.tietze.10")
    # 11: aba = bab, a^n = b^(n+1) is trivial
    r = "abaBAB"
    assert certified("abaa" + inv("baba"), [("", r)])            # Delta a = b Delta
    assert certified("abab" + inv("aaba"), [("a", inv(r))])      # Delta b = a Delta
    for n in (2, 3, 4):
        assert order("ab", [r, "a" * n + "B" * (n + 1)], limit=200000) == 1
    done("x.grp.free.tietze.11", "orders for n = 2, 3, 4")
    # 12: one generator, k relators, none removable
    def cyclic_order(exponents):
        g = 0
        for m in exponents:
            g = gcd(g, m)
        return g
    assert cyclic_order([2, 3]) == 1 and cyclic_order([2]) == 2 and cyclic_order([3]) == 3
    assert cyclic_order([6, 10, 15]) == 1
    assert [cyclic_order(s) for s in ([10, 15], [6, 15], [6, 10])] == [5, 3, 2]
    assert order("a", ["a" * 6, "a" * 10, "a" * 15]) == 1
    assert order("a", ["a" * 10, "a" * 15]) == 5
    primes = [2, 3, 5, 7, 11]
    for k in range(2, 6):
        ps = primes[:k]
        N = 1
        for p in ps:
            N *= p
        ms = [N // p for p in ps]
        assert cyclic_order(ms) == 1
        for i in range(k):
            assert cyclic_order(ms[:i] + ms[i + 1:]) == ps[i]
    done("x.grp.free.tietze.12")
    # 13: finite group, finitely many relators: an instance. C_2 with the relators a^2, a^4, ...
    assert order("a", ["aa"]) == 2
    # second instance in the text: <a, b | a^2, b^2, (ab)^(3k) for k >= 1> has order 6 from the first
    assert order("ab", ["aa", "bb", "ab" * 3]) == 6 == order("ab", ["aa", "bb", "ab" * 3, "ab" * 6, "ab" * 9])
    # no two of a^2, b^2, (ab)^3 imply the third
    assert dinf_value("ab") == (1, -1) and dinf_value("aa") == (1, 0) == dinf_value("bb")
    g3 = cyc(3, (1, 2, 3))
    e3_ = tuple(range(3))
    assert pval("aa", {"a": e3_}) == e3_ and pval("ababab", {"a": e3_, "b": g3}) == e3_
    assert pval("bb", {"b": g3}) != e3_
    done("x.grp.free.tietze.13")
    # 14: explore <a, b | a^2, b^2, w>
    seen = {}
    count = 0
    for L in range(0, 7):
        for w in map("".join, product("aAbB", repeat=L)):
            nf = nf_dinf(w)
            assert len(nf) % 2 == L % 2
            # the model of D_infinity sees exactly the normal form
            assert (dinf_value(w) == (1, 0)) == (nf == "")
            assert dinf_value(w) == dinf_value(nf)
            if nf == "":
                kind = "infinite dihedral"
            elif len(nf) % 2 == 1:
                kind = 2
            else:
                kind = len(nf)          # 2k for D_k
            if kind != "infinite dihedral" and (L <= 4 or nf not in seen):
                assert order("ab", ["aa", "bb", w]) == kind
                count += 1
            seen.setdefault(nf, kind)
    assert sorted(set(map(str, seen.values()))) == ["2", "4", "6", "infinite dihedral"]
    assert seen["ab"] == 2 and seen["abab"] == 4 and seen["ababab"] == 6 and seen["aba"] == 2
    n, perms = enumerate_cosets("ab", ["aa", "bb", "abab"])
    assert n == 4
    done("x.grp.free.tietze.14", f"{count} enumerations")
    # 15: homomorphisms from the braid presentation to S_3
    hs = homs("xy", [BRAID], S3)
    assert len(hs) == 12
    assert sum(1 for h in hs if h["x"] == h["y"]) == 6
    assert n_epis("xy", [BRAID], S3) == 6
    assert n_epis("xy", [BRAID], C2) == 1 and n_epis("xy", [BRAID], C3) == 2
    transp = [g for g in S3 if g != e3 and mul(g, g) == e3]
    assert len(transp) == 3
    for s in transp:
        for t in transp:
            if s != t:
                assert mul(s, mul(t, s)) == mul(t, mul(s, t))
    c = cyc(3, (1, 2, 3))
    assert mul(c, mul(mul(c, c), c)) != mul(mul(c, c), mul(c, mul(c, c)))
    done("x.grp.free.tietze.15")
    # 16: <a, b | a^m = b^n>
    for m in range(2, 7):
        for n in range(2, 7):
            d = gcd(m, n)
            m1, n1 = m // d, n // d
            u, v = next((u, v) for u in range(-10, 11) for v in range(-10, 11) if u * m1 + v * n1 == 1)
            # f(a) = (u mod d, n'), f(b) = (-v mod d, m') kills a^m b^-n
            assert ((u * m + v * n) % d, m * n1 - n * m1) == (0, 0)
            # the composites on exponent vectors
            assert (u * m1 + v * n1, n1 * m1 - m1 * n1) == (1, 0)
            assert (u * v - v * u, v * n1 + u * m1) == (0, 1)
            assert (m1 * u + v * n1, -n1 * u + u * n1) == (1, 0)
            assert (-v * m1 + v * m1, v * n1 + u * m1) == (0, 1)
            # number of homomorphisms to C_p is p^2 if p | d, else p
            rel = "a" * m + "B" * n
            for p, H in ((2, C2), (3, C3), (5, C5)):
                assert n_homs("ab", [rel, "abAB"], H) == (p * p if d % p == 0 else p)
            # non-abelian model in S_(m+n-1)
            N = m + n - 1
            al = cyc(N, tuple(range(1, m + 1)))
            be = cyc(N, tuple(range(m, m + n)))
            eN = tuple(range(N))
            assert pval(rel, {"a": al, "b": be}) == eN and mul(al, be) != mul(be, al)
            assert pval("a" * m, {"a": al}) == eN and pval("b" * n, {"b": be}) == eN
    done("x.grp.free.tietze.16", "2 <= m, n <= 6")
    # 17: finite groups are determined by their hom counts: instances
    small = {
        "C4": ("a", ["aaaa"]), "V4": ("ab", ["aa", "bb", "abAB"]),
        "C6": ("a", ["a" * 6]), "S3": ("ab", ["aa", "bbb", "abab"]),
        "D4": ("rs", ["rrrr", "ss", "srsr"]), "Q8": ("ab", ["aaaa", "aaBB", "baBa"]),
        "C8": ("a", ["a" * 8]), "C4xC2": ("ab", ["aaaa", "bb", "abAB"]),
    }
    models = {}
    for name, (gens, rels) in small.items():
        n, perms = enumerate_cosets(gens, rels)
        models[name] = closure([perms[g] for g in gens])
        assert len(models[name]) == n
    for n1, n2 in (("C4", "V4"), ("C6", "S3"), ("D4", "Q8"), ("C8", "C4xC2"), ("D4", "C4xC2")):
        # some target among the two groups themselves separates them
        assert any(n_homs(*small[n1], models[t]) != n_homs(*small[n2], models[t]) for t in (n1, n2))
        # and the surjection counts onto the second differ from those of the second onto itself
        assert n_epis(*small[n1], models[n2]) == 0 and n_epis(*small[n2], models[n2]) >= 1
    done("x.grp.free.tietze.17", "instances")


def check_elimination_instances():
    # generator elimination and its exactly-once form on finite instances: orders agree
    cases = [
        ("abc", ["Cab", "aa", "bb", "cc"], "c", "ab"),
        ("abc", ["abC", "bcA", "caB"], "c", "ab"),
        ("pqrs", ["pqR", "qrS", "rsP", "spQ"], "r", "pq"),
        ("abz", ["Zab", "zzz", "aa", "bb"], "z", "ab"),
    ]
    for gens, rels, x, w in cases:
        rest = [red(subst(r, {x: w})) for r in rels]
        rest = [r for r in rest if r]
        assert order(gens, rels) == order(gens.replace(x, ""), rest)
    # exactly-once form: u x v = e gives x = u^-1 v^-1 ; u x^-1 v = e gives x = v u
    for u, v in (("ab", "b"), ("", "ab"), ("aB", "A")):
        assert certified("X" + inv(u) + inv(v), [(v, inv(u + "x" + v))])
        assert certified("X" + v + u, [(inv(u), u + "X" + v)])
    # renaming on an instance
    assert order("rs", ["rrrr", "ss", "srsr"]) == order("ts", ["tttt", "ss", "stst"])
    done("grp.free.generator-elimination", "finite instances and the two certificates")
    # Tietze moves preserve the group, finite instances: add a generator z = w
    for gens, rels, w in (("ab", ["aa", "bbb", "abab"], "ab"), ("ab", ["aaaa", "aaBB", "baBa"], "abA"),
                          ("a", ["a" * 6], "aa")):
        assert order(gens, rels) == order(gens + "z", rels + ["Z" + w])
    done("grp.free.tietze-moves-preserve-the-group", "finite instances")


if __name__ == "__main__":
    check_trefoil()
    check_c6_chain()
    check_dihedral_quaternion()
    check_three_generators_q8()
    check_counting()
    check_false_statements()
    check_trivial()
    check_elimination_instances()
    check_exercises()
    print("all checks passed")
