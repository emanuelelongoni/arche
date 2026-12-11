"""Checks of the concrete claims in 13-nielsen-schreier.md.

Run from the cluster directory: python3 checks/nielsen_schreier.py
Plain Python; no third-party package is needed.

Conventions, as in the lesson:
- A word in a, b is a tuple of non-zero integers: 1, -1 for a, a^-1 and 2, -2 for
  b, b^-1.  It is reduced if no two neighbours add to zero.  Elements of F(a, b) are
  reduced words; mul reduces the concatenation.
- A subgroup H is given by a right action of the letters on a set of points with a
  base point: H is the set of words that carry the base point to itself, and the
  right coset H g corresponds to the point that g carries the base point to.
  For a kernel of a homomorphism onto a group Q the points are the elements of Q
  and the letter y carries q to q * phi(y).
- A transversal is a dictionary from points to reduced words.
- The script proves no general statement.  Claims about all products of Schreier
  generators are tested on all products up to a stated number of factors; the
  Check record and the doubts file say which claims are tested in that way only.
"""
from itertools import product, permutations
import random

NAMES = {1: "a", -1: "a^-1", 2: "b", -2: "b^-1"}
LETTERS = (1, -1, 2, -2)


def done(unit, note=""):
    print("ok", unit + (" " + note if note else ""))


def red(w):
    out = []
    for y in w:
        if out and out[-1] == -y:
            out.pop()
        else:
            out.append(y)
    return tuple(out)


def is_reduced(w):
    return all(w[i] != -w[i + 1] for i in range(len(w) - 1))


def mul(*ws):
    out = ()
    for w in ws:
        out = red(out + tuple(w))
    return out


def inv(w):
    return tuple(-y for y in reversed(w))


def W(s):
    """Parse 'a b a^-1 b2 a-2' style: tokens a, b, A (=a^-1), B (=b^-1)."""
    table = {"a": 1, "A": -1, "b": 2, "B": -2}
    return tuple(table[c] for c in s if c in table)


def show(w):
    return "".join({1: "a", -1: "A", 2: "b", -2: "B"}[y] for y in w) or "e"


def reduced_words(maxlen, letters=LETTERS):
    """All reduced words of length <= maxlen, in order of length, then lexicographic
    for the order of `letters`."""
    level = [()]
    yield ()
    for _ in range(maxlen):
        nxt = []
        for w in level:
            for y in letters:
                if not w or w[-1] != -y:
                    nxt.append(w + (y,))
        for w in nxt:
            yield w
        level = nxt


class Sub:
    """Subgroup of F(a, b) (or F(a)) given by a right action on points."""

    def __init__(self, step, base):
        self.step = step      # step(point, letter) -> point
        self.base = base

    def pt(self, w, start=None):
        p = self.base if start is None else start
        for y in w:
            p = self.step(p, y)
        return p

    def contains(self, w):
        return self.pt(w) == self.base


def perm_sub(pa, pb, base=0):
    """pa, pb: tuples, the letter a carries point i to pa[i]."""
    ia = tuple(pa.index(i) for i in range(len(pa)))
    ib = tuple(pb.index(i) for i in range(len(pb)))
    tab = {1: pa, -1: ia, 2: pb, -2: ib}
    return Sub(lambda p, y: tab[y][p], base)


def cyclic_sub(n, ia, ib):
    """Kernel of F(a,b) -> Z/n (n = 0 for Z) with a -> ia, b -> ib."""
    def step(p, y):
        d = (ia if abs(y) == 1 else ib) * (1 if y > 0 else -1)
        return (p + d) % n if n else p + d
    return Sub(step, 0)


# --- Schreier machinery ----------------------------------------------------

def check_transversal(sub, T, points=None):
    """T: dict point -> reduced word.  Checks: each word is reduced and leads to its
    point, the base point has the empty word, T is closed under prefixes, and (if
    points is given) T covers exactly those points."""
    assert T[sub.base] == ()
    words = set(T.values())
    assert len(words) == len(T)
    for p, t in T.items():
        assert is_reduced(t) and sub.pt(t) == p
        for i in range(len(t)):
            assert t[:i] in words, ("not prefix closed", show(t))
    if points is not None:
        assert set(T) == set(points)


def gamma(sub, T, t, y):
    return mul(t, (y,), inv(T[sub.pt(t + (y,))]))


def pairs_pm(sub, T, letters=LETTERS, window=None):
    """The pairs (t, y), t in T, y a letter or inverse letter, with t y not in T."""
    words = set(T.values())
    out = []
    for p, t in T.items():
        for y in letters:
            q = sub.step(p, y)
            if q not in T:
                assert window is not None
                continue
            if mul(t, (y,)) not in words:
                out.append((t, y))
    return out


def iota(sub, T, pair):
    t, y = pair
    return (T[sub.pt(t + (y,))], -y)


def check_schreier_basis(sub, T, letters=LETTERS, nfactors=3, interior=None):
    """Checks, for the transversal T of sub, the claims of the proof
    grp.free.schreier-basis.proof-the-middle-letter-survives on instances.
    `interior`: for a window of an infinite transversal, the set of words t for which
    all neighbours are inside the window."""
    P = pairs_pm(sub, T, letters, window=interior)
    if interior is not None:
        P = [p for p in P if p[0] in interior and T[sub.pt(p[0] + (p[1],))] in interior]
    Pset = set(P)
    G = {}
    for (t, y) in P:
        s = T[sub.pt(t + (y,))]
        # (a) reduced as written
        assert is_reduced(t + (y,) + inv(s)), (show(t), y, show(s))
        g = gamma(sub, T, t, y)
        assert g == t + (y,) + inv(s) and g != () and sub.contains(g)
        # the involution
        ip = iota(sub, T, (t, y))
        assert ip in Pset and iota(sub, T, ip) == (t, y)
        assert gamma(sub, T, *ip) == inv(g)
        G[(t, y)] = g
    assert len(set(G.values())) == len(G)          # gamma is injective on the pairs
    # (c) the junction, all ordered pairs of pairs
    for p in P:
        for q in P:
            if q == iota(sub, T, p):
                continue
            (t, y), (t2, y2) = p, q
            s, s2 = T[sub.pt(t + (y,))], T[sub.pt(t2 + (y2,))]
            predicted = t + (y,) + mul(inv(s), t2) + (y2,) + inv(s2)
            assert is_reduced(predicted) and mul(G[p], G[q]) == predicted
    # (d) products of up to nfactors factors
    count = 0
    def extend(seq, word_pred, value):
        nonlocal count
        if seq:
            assert is_reduced(word_pred) and word_pred == value and len(value) >= len(seq)
            count += 1
        if len(seq) == nfactors:
            return
        for q in P:
            if seq and q == iota(sub, T, seq[-1]):
                continue
            t2, y2 = q
            s2 = T[sub.pt(t2 + (y2,))]
            if not seq:
                extend([q], t2 + (y2,) + inv(s2), G[q])
            else:
                t, y = seq[-1]
                s = T[sub.pt(t + (y,))]
                cut = len(word_pred) - len(s)
                assert word_pred[cut:] == inv(s)
                extend(seq + [q], word_pred[:cut] + mul(inv(s), t2) + (y2,) + inv(s2),
                       mul(value, G[q]))
    extend([], (), ())
    basis = [G[(t, y)] for (t, y) in P if y > 0]
    return basis, count


def schreier_basis(sub, T, gens=(1, 2)):
    """The list of (t, x, gamma) for x in gens, in the order of T."""
    return [(t, x, gamma(sub, T, t, x)) for t in T.values() for x in gens]


def rewrite(sub, T, w):
    """Proof A of Schreier's lemma: w in H as a list of (t, y) with product of the
    gamma(t, y) equal to w; trivial factors are dropped."""
    out, t = [], ()
    for y in w:
        g = gamma(sub, T, t, y)
        if g != ():
            out.append((t, y))
        t = T[sub.pt(t + (y,))]
    assert t == ()
    v = ()
    for (t, y) in out:
        v = mul(v, gamma(sub, T, t, y))
    assert v == red(w)
    return out


def shortlex_transversal(sub, npoints, letters=LETTERS, maxlen=12):
    T = {}
    for w in reduced_words(maxlen, letters):
        p = sub.pt(w)
        if p not in T:
            T[p] = w
            if len(T) == npoints:
                break
    return T


def free_up_to(gens, n):
    """No non-empty reduced word of length <= n in gens has value e."""
    k = len(gens)
    letters = [(i, 1) for i in range(k)] + [(i, -1) for i in range(k)]
    vals = {(i, 1): gens[i] for i in range(k)}
    vals.update({(i, -1): inv(gens[i]) for i in range(k)})
    level = [((), ())]
    for _ in range(n):
        nxt = []
        for (last, v) in level:
            for l in letters:
                if last and last == (l[0], -l[1]):
                    continue
                v2 = mul(v, vals[l])
                if v2 == ():
                    return False
                nxt.append((l, v2))
        level = nxt
    return True


# ---------------------------------------------------------------------------

EVEN = cyclic_sub(2, 1, 1)
K3 = cyclic_sub(3, 1, 1)


def check_pair():
    T = {0: (), 1: W("a")}
    check_transversal(EVEN, T, range(2))
    sb = schreier_basis(EVEN, T)
    assert [g for (_, _, g) in sb] == [(), W("bA"), W("aa"), W("ab")]
    u, v, w = W("bA"), W("aa"), W("ab")
    # the sixteen two-letter words as products of u, v, w and inverses
    table = {
        "aa": [v], "ab": [w], "aA": [], "aB": [inv(u)],
        "ba": [u, v], "bb": [u, w], "bA": [u], "bB": [],
        "Aa": [], "Ab": [inv(v), w], "AA": [inv(v)], "AB": [inv(v), inv(u)],
        "Ba": [inv(w), v], "Bb": [], "BA": [inv(w)], "BB": [inv(w), inv(u)],
    }
    assert len(table) == 16
    for k, fac in table.items():
        assert mul(*fac) == red(W(k)), k
    assert free_up_to([u, v, w], 6)
    # a^2 is not (ab)(ba^-1)^-1 in F, but the images in Z x Z agree
    assert mul(w, inv(u)) == W("abaB") != v
    def ab(wd):
        return (sum((1 if y > 0 else -1) for y in wd if abs(y) == 1),
                sum((1 if y > 0 else -1) for y in wd if abs(y) == 2))
    assert (ab(u), ab(v), ab(w)) == ((-1, 1), (2, 0), (1, 1))
    assert ab(v) == (ab(w)[0] - ab(u)[0], ab(w)[1] - ab(u)[1])
    # D = {x + y even} is generated by (2,0), (1,1): (x, y) = ((x-y)/2)(2,0) + y(1,1)
    for x in range(-4, 5):
        for y in range(-4, 5):
            if (x + y) % 2 == 0:
                m = (x - y) // 2
                assert (2 * m + y, y) == (x, y)
    done("grp.free.pair-even-words-and-even-sums")
    done("grp.free.eg-even-length-subgroup",
         "basis " + ", ".join(show(g) for (_, _, g) in sb if g))
    # rewriting b a b a^-1 ... used in the example
    return T


def check_examples():
    # --- even-length subgroup, in full
    T = {0: (), 1: W("a")}
    basis, n = check_schreier_basis(EVEN, T, nfactors=5)
    assert sorted(basis) == sorted([W("bA"), W("aa"), W("ab")])
    w = W("baBBab")       # b a b^-1 b^-1 a b
    assert EVEN.contains(w)
    r = rewrite(EVEN, T, w)
    assert r == [((), 2), (W("a"), 1), ((), -2), (W("a"), -2), (W("a"), 2)]
    fac = [gamma(EVEN, T, t, y) for (t, y) in r]
    u, v, x = W("bA"), W("aa"), W("ab")
    assert fac == [u, v, inv(x), inv(u), x]            # u v w^-1 u^-1 w
    # the inverse pairs and the six neighbouring tiles
    assert gamma(EVEN, T, (), -1) == inv(v) and gamma(EVEN, T, (), -2) == inv(x)
    assert gamma(EVEN, T, W("a"), -2) == inv(u) and gamma(EVEN, T, W("a"), -1) == ()
    assert len(pairs_pm(EVEN, T)) == 6
    assert {mul(u, t) for t in T.values()} == {W("bA"), W("b")}

    # --- kernel onto C3
    T3 = {0: (), 1: W("a"), 2: W("aa")}
    check_transversal(K3, T3, range(3))
    sb = schreier_basis(K3, T3)
    assert [g for (_, _, g) in sb] == [(), W("bA"), (), W("abAA"), W("aaa"), W("aab")]
    basis3, n = check_schreier_basis(K3, T3, nfactors=4)
    assert len(basis3) == 4
    done("grp.free.eg-kernel-onto-c3", "%d products checked" % n)

    # --- kernel onto S3: a -> r = (1 2 3), b -> s = (1 2); permutations as tuples
    # p with p[i] the image of i (points 0, 1, 2), composed right to left.
    def comp(p, q):
        return tuple(p[q[i]] for i in range(3))
    idp, r, s = (0, 1, 2), (1, 2, 0), (1, 0, 2)
    r2 = comp(r, r)
    assert comp(r, s) == (2, 1, 0) and comp(r2, s) == (0, 2, 1) and comp(s, r) == comp(r2, s)
    img = {1: r, -1: r2, 2: s, -2: s}
    KS3 = Sub(lambda p, y: comp(p, img[y]), idp)
    TS = {idp: (), r: W("a"), r2: W("aa"), s: W("b"), comp(r, s): W("ab"), comp(r2, s): W("aab")}
    check_transversal(KS3, TS, [idp, r, r2, s, comp(r, s), comp(r2, s)])
    sb = schreier_basis(KS3, TS)
    nontrivial = [g for (_, _, g) in sb if g]
    assert nontrivial == [W("aaa"), W("baBAA"), W("bb"), W("abaB"), W("abbA"), W("aabaBA"), W("aabbAA")]
    assert sum(1 for (_, _, g) in sb if not g) == 5
    basisS, n = check_schreier_basis(KS3, TS, nfactors=3)
    assert len(basisS) == 7
    done("grp.free.eg-kernel-onto-s3", "seven generators; %d products checked" % n)

    # --- normal closure of a: kernel of a -> 0, b -> 1 onto Z; window |n| <= 6
    NC = cyclic_sub(0, 0, 1)
    TN = {n: ((2,) * n if n >= 0 else (-2,) * (-n)) for n in range(-6, 7)}
    check_transversal(NC, TN)
    interior = {TN[n] for n in range(-5, 6)}
    for n in range(-5, 6):
        assert gamma(NC, TN, TN[n], 2) == ()
        assert gamma(NC, TN, TN[n], 1) == mul(TN[n], W("a"), inv(TN[n]))
    basisN, n = check_schreier_basis(NC, TN, nfactors=3, interior=interior)
    assert len(basisN) == 11
    done("grp.free.eg-normal-closure-of-a-by-a-transversal", "window |n| <= 5")

    # --- Z x Z on the grid, D_infinity on the line
    # grid: the closed walk (0,0),(1,0),(1,1),(0,1),(0,0) is a cycle; translations fix nothing
    cyc = [(0, 0), (1, 0), (1, 1), (0, 1)]
    assert len(set(cyc)) == 4
    for (m, n) in product(range(-3, 4), repeat=2):
        if (m, n) != (0, 0):
            assert all((x + m, y + n) != (x, y) for (x, y) in cyc)
    # line: n -> -n fixes 0; n -> 1 - n swaps 0 and 1; both have order 2
    f = lambda n: -n
    g = lambda n: 1 - n
    assert f(0) == 0 and (g(0), g(1)) == (1, 0)
    assert all(f(f(n)) == n and g(g(n)) == n for n in range(-5, 6))
    assert all(g(f(n)) == n + 1 for n in range(-5, 6))      # the composite is a translation
    done("grp.free.eg-grid-and-line")

    # --- Nielsen moves on {ab, aba, b^-1}
    steps = [[W("ab"), W("aba"), W("B")]]
    cur = list(steps[0])
    cur[1] = mul(inv(cur[0]), cur[1]); steps.append(list(cur))
    assert cur == [W("ab"), W("a"), W("B")]
    cur[0] = mul(inv(cur[1]), cur[0]); steps.append(list(cur))
    assert cur == [W("b"), W("a"), W("B")]
    cur[2] = mul(cur[0], cur[2]); steps.append(list(cur))
    assert cur == [W("b"), W("a"), ()]
    assert [sum(len(x) for x in st) for st in steps] == [6, 4, 3, 2]
    u1, u2, u3 = steps[0]
    assert mul(inv(u1), u2) == W("a") and inv(u3) == W("b")
    assert mul(inv(u1), u2, inv(u3), inv(u1)) == ()
    done("grp.free.eg-nielsen-moves-on-three-words")
    return T3, KS3, TS


def check_shortlex():
    # least-word transversals for the order a < a^-1 < b < b^-1
    T3 = shortlex_transversal(K3, 3)
    assert sorted(T3.values()) == sorted([(), W("a"), W("A")])
    check_transversal(K3, T3, range(3))
    rng = random.Random(7)
    tested = 0
    for n in (2, 3, 4, 5, 6, 7):
        for _ in range(40):
            pa = list(range(n)); pb = list(range(n)); rng.shuffle(pa); rng.shuffle(pb)
            sub = perm_sub(tuple(pa), tuple(pb))
            # the orbit of the base point
            orb, todo = {0}, [0]
            while todo:
                p = todo.pop()
                for y in LETTERS:
                    q = sub.step(p, y)
                    if q not in orb:
                        orb.add(q); todo.append(q)
            T = shortlex_transversal(sub, len(orb))
            check_transversal(sub, T, orb)
            # members are shortest in their cosets (breadth-first distance)
            dist, layer = {0: 0}, [0]
            while layer:
                nxt = []
                for p in layer:
                    for y in LETTERS:
                        q = sub.step(p, y)
                        if q not in dist:
                            dist[q] = dist[p] + 1; nxt.append(q)
                layer = nxt
            assert all(len(T[p]) == dist[p] for p in orb)
            if len(orb) <= 5:
                check_schreier_basis(sub, T, nfactors=3)
            else:
                check_schreier_basis(sub, T, nfactors=2)
            tested += 1
    done("grp.free.schreier-transversal.proof-least-word-in-each-coset",
         "%d random subgroups of index <= 7" % tested)
    done("grp.free.schreier-basis.proof-the-middle-letter-survives",
         "tested on the same subgroups; general argument not checked")


def check_false():
    # any transversal: F(a), H = <a^2>, T = {e, a^3}
    H = Sub(lambda p, y: (p + (1 if y > 0 else -1)) % 2, 0)
    T = {0: (), 1: W("aaa")}
    g1 = gamma(H, T, (), 1)
    g2 = gamma(H, T, W("aaa"), 1)
    assert g1 == W("AA") and g2 == W("aaaa")
    assert mul(g2, g1, g1) == ()                       # a^4 (a^-2)^2 = e: a relation
    assert not is_reduced(W("a") + inv(W("aaa")))      # the word t x rep^-1 is not reduced
    try:
        check_transversal(H, T, range(2)); ok = True
    except AssertionError:
        ok = False
    assert not ok                                      # not closed under prefixes
    done("grp.free.false-any-transversal-gives-a-basis")

    # prefix closed but not shortest: {e, a, aa} for the kernel onto C3
    assert K3.pt(W("aa")) == K3.pt(W("B")) == 2
    done("grp.free.false-schreier-transversal-has-shortest-representatives")

    # C2 on one edge: the swap fixes no vertex and maps the edge to itself
    swap = {0: 1, 1: 0}
    assert all(swap[v] != v for v in swap) and {swap[0], swap[1]} == {0, 1}
    done("grp.free.false-no-fixed-vertex-implies-free")

    # b^n a b^-n: no relation among those with |n| <= 2 up to length 5
    cs = [mul((2,) * n if n >= 0 else (-2,) * -n, W("a"), (-2,) * n if n >= 0 else (2,) * -n)
          for n in range(-2, 3)]
    assert free_up_to(cs, 4)
    done("grp.free.false-subgroups-of-finitely-generated-free-groups-are-finitely-generated")

    # no product of two shortens, and yet there is a relation
    U = [W("aa"), W("ab"), W("bA"), W("bb")]
    S = U + [inv(u) for u in U]
    for x in S:
        for y in S:
            if y != inv(x):
                assert len(mul(x, y)) >= max(len(x), len(y)), (show(x), show(y))
    assert mul(W("bA"), W("ab")) == W("bb")
    assert mul(U[2], U[1], inv(U[3])) == ()
    # the three-factor condition fails for u = bA, v = ab... : |x y z| <= |x| - |y| + |z|
    x, y, z = W("bA"), W("ab"), inv(W("bb"))
    assert len(mul(x, y, z)) == 0 <= len(x) - len(y) + len(z)
    # dropping b^2 leaves the basis of the even-length subgroup
    done("grp.free.false-unshortenable-set-is-a-basis")



def all_index3():
    """All subgroups of index 3 in F(a, b), as transitive right actions on {0,1,2}
    with base point 0, up to relabelling of the points 1, 2."""
    perms = list(permutations(range(3)))
    trans = []
    for pa in perms:
        for pb in perms:
            orb, todo = {0}, [0]
            while todo:
                p = todo.pop()
                for q in (pa[p], pb[p], pa.index(p), pb.index(p)):
                    if q not in orb:
                        orb.add(q); todo.append(q)
            if len(orb) == 3:
                trans.append((pa, pb))
    def relabel(pa, pb, s):
        si = tuple(s.index(i) for i in range(3))
        return (tuple(s[pa[si[i]]] for i in range(3)), tuple(s[pb[si[i]]] for i in range(3)))
    subs = set()
    for (pa, pb) in trans:
        subs.add(min(relabel(pa, pb, s) for s in perms if s[0] == 0))
    classes = set()
    for (pa, pb) in trans:
        classes.add(min(relabel(pa, pb, s) for s in perms))
    return trans, sorted(subs), sorted(classes), relabel, perms


def check_exercises(T3, KS3, TS):
    # Ex 1: kernel onto C2, a -> 1, b -> 0
    S1 = cyclic_sub(2, 1, 0)
    T = {0: (), 1: W("a")}
    check_transversal(S1, T, range(2))
    assert [g for (_, _, g) in schreier_basis(S1, T)] == [(), W("b"), W("aa"), W("abA")]
    check_schreier_basis(S1, T, nfactors=5)
    assert [g for (_, _, g) in schreier_basis(S1, {0: (), 1: W("A")})] == [W("aa"), W("b"), (), W("Aba")]
    done("x.grp.free.nielsen-schreier.01")

    # Ex 2: the transversal {e, b, ab} of the kernel onto C3 is not closed under prefixes
    T2 = {0: (), 1: W("b"), 2: W("ab")}
    try:
        check_transversal(K3, T2, range(3)); ok = True
    except AssertionError:
        ok = False
    assert not ok and all(K3.pt(T2[p]) == p for p in T2)
    g2 = [g for (_, _, g) in schreier_basis(K3, T2)]
    assert g2 == [W("aB"), (), W("baBA"), W("bA"), W("aba"), W("abb")]
    assert len(set(g for g in g2 if g)) == 5 and mul(g2[0], g2[3]) == ()
    done("x.grp.free.nielsen-schreier.02")

    # Ex 3: kernel onto V4
    V = Sub(lambda p, y: (p[0] ^ (abs(y) == 1), p[1] ^ (abs(y) == 2)), (0, 0))
    T = {(0, 0): (), (1, 0): W("a"), (0, 1): W("b"), (1, 1): W("ab")}
    check_transversal(V, T, T.keys())
    sb = [g for (_, _, g) in schreier_basis(V, T)]
    assert sb == [(), (), W("aa"), (), W("baBA"), W("bb"), W("abaB"), W("abbA")]
    check_schreier_basis(V, T, nfactors=3)
    done("x.grp.free.nielsen-schreier.03")

    # Ex 4: kernel of a, b -> 1 onto Z; window
    Z = cyclic_sub(0, 1, 1)
    T = {n: ((1,) * n if n >= 0 else (-1,) * (-n)) for n in range(-6, 7)}
    check_transversal(Z, T)
    for n in range(-5, 5):
        assert gamma(Z, T, T[n], 1) == ()
        assert gamma(Z, T, T[n], 2) == mul(T[n], W("b"), inv(T[n + 1]))
    interior = {T[n] for n in range(-5, 6)}
    check_schreier_basis(Z, T, nfactors=3, interior=interior)
    assert gamma(Z, T, (), 2) == W("bA") and gamma(Z, T, W("A"), 2) == W("Ab")
    done("x.grp.free.nielsen-schreier.04", "window |n| <= 5")

    # Ex 5: rewriting in the kernel onto C3 with T = {e, a, aa}
    u, v, w, z = W("bA"), W("abAA"), W("aaa"), W("aab")
    name = {u: "u", v: "v", w: "w", z: "z"}
    def as_names(word):
        out = []
        for (t, y) in rewrite(K3, T3, word):
            g = gamma(K3, T3, t, y)
            out.append(name[g] if g in name else name[inv(g)] + "^-1")
        return out
    assert as_names(W("bbb")) == ["u", "v", "z"]
    assert as_names(W("abAB")) == ["v", "u^-1"]
    assert as_names(W("bab")) == ["u", "z"] and as_names(W("aBaB")) == ["u^-1", "u^-1"]
    assert not K3.contains(W("abab"))
    for (t, y, g) in ((W("a"), -2, inv(u)), (W("aa"), -2, inv(v)), ((), -2, inv(z)), ((), -1, inv(w)),
                      (W("a"), -1, ()), (W("aa"), -1, ())):
        assert gamma(K3, T3, t, y) == g
    done("x.grp.free.nielsen-schreier.05")

    # Ex 6: number of Schreier transversals of the kernel onto C3
    words = [x for x in reduced_words(2)]
    count, sizes = 0, set()
    found = []
    for trio in product(words, repeat=2):
        t1, t2 = trio
        if K3.pt(t1) == 1 and K3.pt(t2) == 2:
            T = {0: (), 1: t1, 2: t2}
            try:
                check_transversal(K3, T, range(3))
            except AssertionError:
                continue
            count += 1
            b, _ = check_schreier_basis(K3, T, nfactors=3)
            sizes.add(len(b))
            found.append((show(t1), show(t2)))
    assert count == 12 and sizes == {4}, (count, sizes)
    # a Schreier transversal of this subgroup has words of length <= 2
    done("x.grp.free.nielsen-schreier.06", "12 transversals: " + " ".join("{e,%s,%s}" % f for f in found))

    # Ex 7: kernel onto S3 with a -> (1 2), b -> (2 3)
    def comp(p, q):
        return tuple(p[q[i]] for i in range(3))
    idp, s1, s2 = (0, 1, 2), (1, 0, 2), (0, 2, 1)
    img = {1: s1, -1: s1, 2: s2, -2: s2}
    K = Sub(lambda p, y: comp(p, img[y]), idp)
    T = {idp: (), s1: W("a"), s2: W("b"), comp(s1, s2): W("ab"), comp(s2, s1): W("ba"),
         comp(comp(s1, s2), s1): W("aba")}
    check_transversal(K, T, T.keys())
    assert len(T) == 6
    assert comp(comp(s1, s2), s1) == comp(comp(s2, s1), s2) == (2, 1, 0)
    sb = [g for (_, _, g) in schreier_basis(K, T) if g]
    assert sb == [W("aa"), W("bb"), W("abbA"), W("baaB"), W("babABA"), W("abaa") + W("BA"), W("ababAB")], [show(g) for g in sb]
    check_schreier_basis(K, T, nfactors=3)
    done("x.grp.free.nielsen-schreier.07", " ".join(show(g) for g in sb))

    # Ex 8: a^2, ab, b^2 and the even-length subgroup; a^2, b^2 alone
    u, v, w = W("bA"), W("aa"), W("ab")
    assert mul(u, w) == W("bb") and mul(W("bb"), inv(w)) == u
    assert free_up_to([W("aa"), W("ab"), W("bb")], 6)
    assert free_up_to([W("aa"), W("bb")], 8)
    # ab is not in <a^2, b^2>: every non-empty reduced product of a^2, b^2 has all blocks even
    done("x.grp.free.nielsen-schreier.08")

    # Ex 11: the transversal {e, a^3} of the even-length subgroup
    T11 = {0: (), 1: W("aaa")}
    g11 = [g for (_, _, g) in schreier_basis(EVEN, T11)]
    assert g11 == [W("AA"), W("bAAA"), W("aaaa"), W("aaab")]
    assert mul(g11[2], g11[0], g11[0]) == () and not is_reduced(W("a") + inv(W("aaa")))
    done("x.grp.free.nielsen-schreier.11")

    # Ex 18(c): n -> 1 - n and n -> -1 - n on the line
    r1 = lambda n: 1 - n
    r2 = lambda n: -1 - n
    for n in range(-8, 9):
        assert r1(r2(n)) == n + 2 and r1(r1(n)) == n and r2(r2(n)) == n
        for k in range(-3, 4):
            assert 2 * k + 1 - n != n and (k == 0 or n + 2 * k != n)
    assert (r1(0), r1(1)) == (1, 0)
    done("x.grp.free.nielsen-schreier.18")
    # Ex on the commutator: aba^-1b^-1 is cyclically reduced, not a square of a word
    c = W("abAB")
    assert c[0] != -c[-1] and c[:2] != c[2:]
    # elements commuting with c, among reduced words of length <= 6, are powers of c
    pw = {(): 0, c: 1, inv(c): -1}
    for g in reduced_words(6):
        if mul(g, c) == mul(c, g):
            assert g in pw, show(g)
    done("x.grp.free.nielsen-schreier.15", "centraliser of the commutator, words of length <= 6")

    # Explore: subgroups of index 3
    trans, subs, classes, relabel, perms = all_index3()
    assert len(trans) == 26 and len(subs) == 13 and len(classes) == 7
    rows = []
    normal = 0
    for cl in classes:
        # the subgroups in the class: all relabellings, each normalised to fix the base point
        members = set()
        for s_ in perms:
            pa, pb = relabel(cl[0], cl[1], s_)
            members.add(min(relabel(pa, pb, t_) for t_ in perms if t_[0] == 0))
        if len(members) == 1:
            normal += 1
        rep = sorted(members)[0]
        sub = perm_sub(rep[0], rep[1])
        T = shortlex_transversal(sub, 3)
        check_transversal(sub, T, range(3))
        b, _ = check_schreier_basis(sub, T, nfactors=3)
        assert len(b) == 4
        rows.append((rep, len(members), [show(T[p]) for p in range(3)], [show(g) for g in sorted(b, key=lambda g: (len(g), g))]))
    assert normal == 4 and sorted(r[1] for r in rows) == [1, 1, 1, 1, 3, 3, 3]
    for sbg in subs:
        sub = perm_sub(sbg[0], sbg[1])
        T = shortlex_transversal(sub, 3)
        b, _ = check_schreier_basis(sub, T, nfactors=2)
        assert len(b) == 4
    # the seven rows of the table in the solution: (a on points, b on points) with points
    # 0, 1, 2 standing for the cosets 1, 2, 3; class size; transversal; basis
    expected = {
        ((0, 1, 2), (1, 2, 0)): (1, "e b B", "a Bab baB bbb"),
        ((1, 2, 0), (0, 1, 2)): (1, "e a A", "b Aba aaa abA"),
        ((1, 2, 0), (1, 2, 0)): (1, "e a A", "Ab bA aaa aba"),
        ((1, 2, 0), (2, 0, 1)): (1, "e a A", "ab ba AbA aaa"),
        ((0, 2, 1), (1, 0, 2)): (3, "e b ba", "a bb baaB babAB"),
        ((0, 2, 1), (1, 2, 0)): (3, "e b B", "a BaB bab bbb"),
        ((1, 2, 0), (0, 2, 1)): (3, "e a A", "b AbA aaa aba"),
    }
    assert {r[0]: (r[1], " ".join(r[2]), " ".join(r[3])) for r in rows} == expected
    done("x.grp.free.nielsen-schreier.19", "13 subgroups of index 3 in 7 classes, 4 of them normal")


def check_free_product_tree():
    """The tree of the last exercise for C2 * C3, in the model PSL_2(Z) = <S> * <U>
    (grp.free.psl2z-is-free-product): matrices up to sign."""
    def mm(M, N):
        return (M[0] * N[0] + M[1] * N[2], M[0] * N[1] + M[1] * N[3],
                M[2] * N[0] + M[3] * N[2], M[2] * N[1] + M[3] * N[3])
    def norm(M):
        neg = tuple(-x for x in M)
        return max(M, neg)
    I, S, U = (1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1)
    assert norm(mm(S, S)) == I and norm(mm(U, mm(U, U))) == I and norm(mm(U, U)) != I
    U2 = mm(U, U)
    A = [I, S]
    B = [I, U, U2]
    def vA(g):
        return ("A", frozenset(norm(mm(g, a)) for a in A))
    def vB(g):
        return ("B", frozenset(norm(mm(g, b)) for b in B))
    # edges: the elements g with reduced sequence of length <= 9
    level, seen = [I], {I}
    for _ in range(9):
        nxt = []
        for g in level:
            for x in (S, U, U2):
                h = norm(mm(g, x))
                if h not in seen:
                    seen.add(h); nxt.append(h)
        level = nxt
    edges = {g: (vA(g), vB(g)) for g in seen}
    assert len(set(edges.values())) == len(edges)
    verts = {v for e in edges.values() for v in e}
    # connected
    adj = {v: set() for v in verts}
    for (x, y) in edges.values():
        adj[x].add(y); adj[y].add(x)
    start = vA(I)
    comp, todo = {start}, [start]
    while todo:
        p = todo.pop()
        for q in adj[p]:
            if q not in comp:
                comp.add(q); todo.append(q)
    assert comp == verts and len(verts) == len(edges) + 1      # a finite tree
    done("x.grp.free.nielsen-schreier.20", "ball of %d edges is a tree" % len(edges))


if __name__ == "__main__":
    check_pair()
    T3, KS3, TS = check_examples()
    check_shortlex()
    check_false()
    check_exercises(T3, KS3, TS)
    check_free_product_tree()
    print("all checks passed")
