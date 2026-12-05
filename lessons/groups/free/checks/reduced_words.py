"""Checks of the concrete claims in 03-reduced-words.md.

Run from the cluster directory: python3 checks/reduced_words.py
A word is a Python string: a lower-case letter x stands for the symbol x and the
upper-case letter X for its formal inverse x^-1. The empty word is "".
Permutations of {1, 2, 3} compose right to left, as in the lesson.
"""
from itertools import permutations, product


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Words, removal steps, reduced forms


def inv_letter(y):
    return y.swapcase()


def inv(w):
    return "".join(inv_letter(y) for y in reversed(w))


def is_reduced(w):
    return all(w[i + 1] != inv_letter(w[i]) for i in range(len(w) - 1))


def removals(w):
    """All removal steps from w, as (place, result); places count from 0."""
    return [(i, w[:i] + w[i + 2:]) for i in range(len(w) - 1) if w[i + 1] == inv_letter(w[i])]


def all_sequences(w):
    """Every removal sequence from w that cannot be continued, as a list of (place, word) steps."""
    steps = removals(w)
    if not steps:
        return [[]]
    return [[(i, v)] + rest for i, v in steps for rest in all_sequences(v)]


def reachable(w):
    seen, frontier, edges = {w}, [w], set()
    while frontier:
        x = frontier.pop()
        for i, v in removals(x):
            edges.add((x, i, v))
            if v not in seen:
                seen.add(v)
                frontier.append(v)
    return seen, edges


def rho(w):
    """Single left-to-right pass (the walk of Proof D)."""
    out = []
    for y in w:
        if out and out[-1] == inv_letter(y):
            out.pop()
        else:
            out.append(y)
    return "".join(out)


def words(alphabet, n):
    return ["".join(t) for t in product(alphabet, repeat=n)]


def letters(symbols):
    return list(symbols) + [s.upper() for s in symbols]


def reduced_words(symbols, max_len):
    L = letters(symbols)
    return [w for n in range(max_len + 1) for w in words(L, n) if is_reduced(w)]


def junction(u, v):
    """The longest c with u = u'c and v = c^-1 v'; returns (u', c, v')."""
    k = 0
    while k < min(len(u), len(v)) and u[len(u) - 1 - k] == inv_letter(v[k]):
        k += 1
    return u[:len(u) - k], u[len(u) - k:], v[k:]


# The uniqueness theorem itself, on all words of length <= 8 in two symbols (instances only)
L2 = letters("ab")
for n in range(9):
    for w in words(L2, n):
        ends = {seq[-1][1] if seq else w for seq in all_sequences(w)} if n <= 6 else None
        if ends is not None:
            assert ends == {rho(w)}, w
        # every removal step keeps the reduced form (the inductive heart of every proof)
        assert all(rho(v) == rho(w) for _, v in removals(w))
        assert is_reduced(rho(w)) and (len(w) - len(rho(w))) % 2 == 0
print("instances: uniqueness of reduced forms on all words of length <= 8 in a, b (full search to length 6)")

# The junction formula on all pairs of reduced words of length <= 4 (instances only)
R4 = reduced_words("ab", 4)
for u in R4:
    for v in R4:
        u1, c, v1 = junction(u, v)
        assert u == u1 + c and v == inv(c) + v1
        assert is_reduced(u1 + v1) and rho(u + v) == u1 + v1
        assert len(rho(u + v)) == len(u) + len(v) - 2 * len(c)
print("instances: grp.free.reduced-product-length on all pairs of reduced words of length <= 4")

# ---------------------------------------------------------------------------
# grp.free.pair-two-orders-of-cancelling

w = "abBAab"
assert [i for i, _ in removals(w)] == [1, 3]          # b b^-1 in letters 2,3 and a^-1 a in letters 4,5
assert dict(removals(w)) == {1: "aAab", 3: "abBb"}
assert [i for i, _ in removals("aAab")] == [0, 1] and {v for _, v in removals("aAab")} == {"ab"}
assert [i for i, _ in removals("abBb")] == [1, 2] and {v for _, v in removals("abBb")} == {"ab"}
seqs = all_sequences(w)
assert len(seqs) == 4 and {s[-1][1] for s in seqs} == {"ab"} and removals("ab") == []


def rewrites(w, rules):
    out = []
    for l, r in rules:
        for i in range(len(w) - len(l) + 1):
            if w[i:i + len(l)] == l:
                out.append(w[:i] + r + w[i + len(l):])
    return out


def irreducible_forms(w, rules, limit=10000):
    seen, frontier, forms = {w}, [w], set()
    while frontier:
        x = frontier.pop()
        nxt = rewrites(x, rules)
        if not nxt:
            forms.add(x)
        for y in nxt:
            if y not in seen:
                seen.add(y)
                frontier.append(y)
                assert len(seen) < limit
    return forms


ABA = [("ab", "a"), ("ba", "b")]
assert rewrites("aba", ABA) == ["aa", "ab"]
assert rewrites("aa", ABA) == [] and rewrites("ab", ABA) == ["a"] and rewrites("a", ABA) == []
assert irreducible_forms("aba", ABA) == {"aa", "a"}
done("grp.free.pair-two-orders-of-cancelling")

# ---------------------------------------------------------------------------
# grp.free.eg-all-removal-sequences

w = "AbBaaBb"
assert len(w) == 7 and [i for i, _ in removals(w)] == [1, 5]
seen, edges = reachable(w)
assert seen == {"AbBaaBb", "AaaBb", "AbBaa", "Aaa", "aBb", "a"}      # five words besides w
assert {(x, v) for x, _, v in edges} == {("AbBaaBb", "AaaBb"), ("AbBaaBb", "AbBaa"), ("AaaBb", "aBb"),
                                       ("AaaBb", "Aaa"), ("AbBaa", "Aaa"), ("aBb", "a"), ("Aaa", "a")}
assert len(edges) == 7
seqs = all_sequences(w)
assert len(seqs) == 3 and {s[-1][1] for s in seqs} == {"a"} and all(len(s) == 3 for s in seqs)
done("grp.free.eg-all-removal-sequences")

# ---------------------------------------------------------------------------
# Proof A: the permutations sigma_y on reduced words, and grp.free.eg-van-der-waerden-steps


def sigma(y, r):
    return r[1:] if r and r[0] == inv_letter(y) else y + r


def sigma_word(w, r):
    for y in reversed(w):
        r = sigma(y, r)
    return r


R5 = reduced_words("ab", 5)
R6 = set(reduced_words("ab", 6))
for y in L2:
    for r in R5:
        assert is_reduced(sigma(y, r)) and sigma(y, r) in R6
        assert sigma(inv_letter(y), sigma(y, r)) == r
for n in range(7):
    for w in words(L2, n):
        assert sigma_word(w, "") == rho(w)
print("instances: the maps sigma_y of Proof A on reduced words of length <= 5; sigma_w(empty) = rho(w) to length 6")

w = "bAaBa"
trace, r = [], ""
for y in reversed(w):
    r = sigma(y, r)
    trace.append(r)
assert trace == ["a", "Ba", "aBa", "Ba", "a"]
assert rho(w) == "a" and dict(removals(w)) == {1: "bBa"} and dict(removals("bBa")) == {0: "a"}
trace, r = [], "b"
for y in reversed(w):
    r = sigma(y, r)
    trace.append(r)
assert trace == ["ab", "Bab", "aBab", "Bab", "ab"]
assert all(sigma_word(w, r) == sigma_word("a", r) for r in R5)        # sigma_w = sigma_a
done("grp.free.eg-van-der-waerden-steps")

# ---------------------------------------------------------------------------
# grp.free.eg-tree-on-two-letters (instances; the unit is marked none for its general count)


def sphere(symbols, k):
    return [w for w in words(letters(symbols), k) if is_reduced(w)]


assert [len(sphere("ab", k)) for k in range(4)] == [1, 4, 12, 36] and 1 + 4 + 12 + 36 == 53
for n, syms in ((1, "a"), (2, "ab"), (3, "abc")):
    for k in range(1, 6 if n < 3 else 5):
        assert len(sphere(syms, k)) == 2 * n * (2 * n - 1) ** (k - 1)


def walk(w):
    out = [""]
    for y in w:
        out.append(rho(out[-1] + y))
    return out


assert walk("abBBa") == ["", "a", "ab", "a", "aB", "aBa"] and rho("abBBa") == "aBa"
assert walk("aBa") == ["", "a", "aB", "aBa"]
for n in range(7):
    for w in words(L2, n):
        ws = walk(w)
        assert all(abs(len(ws[i]) - len(ws[i - 1])) == 1 for i in range(1, len(ws)))
        assert (all(len(ws[i]) == i for i in range(len(ws)))) == is_reduced(w)
print("instances: grp.free.eg-tree-on-two-letters and statement 3 of grp.free.tree-of-reduced-words to length 6")

# ---------------------------------------------------------------------------
# Rewriting systems: grp.free.eg-systems-without-unique-forms, grp.free.eg-sorting-system (instances)

SWAP = [("ab", "ba"), ("ba", "ab")]
assert rewrites("ab", SWAP) == ["ba"] and rewrites("ba", SWAP) == ["ab"]
for n in range(6):
    for w in words("ab", n):
        if not rewrites(w, SWAP):
            assert set(w) <= {"a"} or set(w) <= {"b"}
        seen = {w}
        frontier = [w]
        while frontier:
            x = frontier.pop()
            for y in rewrites(x, SWAP):
                if y not in seen:
                    seen.add(y)
                    frontier.append(y)
        assert seen == {"".join(q) for q in permutations(w)}       # every rearrangement is reached
print("instances: the swapping system of grp.free.eg-systems-without-unique-forms to length 5")

SORT = [("ba", "ab")]
for n in range(8):
    for w in words("ab", n):
        assert irreducible_forms(w, SORT) == {"a" * w.count("a") + "b" * w.count("b")}
print("instances: grp.free.eg-sorting-system on all words of length <= 7")

# ---------------------------------------------------------------------------
# False statements

assert irreducible_forms("aba", ABA) == {"aa", "a"}
for n in range(1, 8):
    for w in words("ab", n):
        assert all(len(v) < len(w) for v in rewrites(w, ABA))       # terminating
done("grp.free.false-terminating-rewriting-has-unique-normal-forms")

FOUR = [("a", "b"), ("b", "a"), ("a", "c"), ("b", "d")]


def reach_all(w, rules):
    seen, frontier = {w}, [w]
    while frontier:
        x = frontier.pop()
        for y in rewrites(x, rules):
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return seen


for n in range(1, 4):
    for w in words("abcd", n):
        one = rewrites(w, FOUR)
        for u1 in one:
            for u2 in one:
                assert reach_all(u1, FOUR) & reach_all(u2, FOUR)      # locally confluent
irr = {x for x in reach_all("a", FOUR) if not rewrites(x, FOUR)}
assert irr == {"c", "d"} and "b" in rewrites("a", FOUR) and "a" in rewrites("b", FOUR)
done("grp.free.false-local-confluence-suffices")

assert is_reduced("a") and is_reduced("A") and rho("aA") == ""
done("grp.free.false-length-is-additive")

w = "abA"
assert is_reduced(w) and rho(w + w) == "abbA" and len(rho(w + w)) == 4
for n in range(1, 7):
    assert rho(w * n) == "a" + "b" * n + "A"
done("grp.free.false-length-of-a-power")

sub = {"a": "xy", "b": "Y"}
assert is_reduced("ab") and is_reduced("xy") and is_reduced("Y")
assert "".join(sub[y] for y in "ab") == "xyY" and not is_reduced("xyY")
done("grp.free.false-substitution-preserves-reducedness")

assert is_reduced("a" + "") and is_reduced("" + "A") and not is_reduced("a" + "" + "A")
R3 = reduced_words("ab", 3)
for u in R3:
    for v in R3:
        if v and is_reduced(u + v):
            for x in R3:
                if is_reduced(v + x):
                    assert is_reduced(u + v + x)
done("grp.free.false-overlapping-reduced-words")

u1, c, v1 = junction("aA", "b")
assert c == "" and u1 + v1 == "aAb" and not is_reduced("aAb") and rho("aAb") == "b"
done("grp.free.false-junction-rule-for-any-words")

# ---------------------------------------------------------------------------
# Exercises

# 01
assert rho("abBAba") == "ba" and rho("Baab" + "B" + "AAAb") == "BAb" and rho("abABbaBA") == ""
seqs = all_sequences("aAabB")
assert len(seqs) == 4 and {s[-1][1] for s in seqs} == {"a"} and all(len(s) == 2 for s in seqs)
assert sorted([i for i, _ in s] for s in seqs) == [[0, 1], [1, 1], [3, 0], [3, 1]]
done("x.grp.free.reduced-words.01")

# 02 (instances; the unit is marked none for its formula)
for n, syms in ((1, "a"), (2, "ab"), (3, "abc")):
    for k in range(0, 6 if n < 3 else 4):
        count = sum(len(sphere(syms, j)) for j in range(k + 1))
        formula = 2 * k + 1 if n == 1 else 1 + n * ((2 * n - 1) ** k - 1) // (n - 1)
        assert count == formula
assert sum(1 for w in words(L2, 4) if rho(w) == "") == 28 == 4 * 3 + 4 * 4
print("instances: x.grp.free.reduced-words.02 (the formula for n <= 3; the count 28)")

# 04 (instances for part (c); the unit is marked none)
u, v = "abABa", "AbaBa"
assert is_reduced(u) and is_reduced(v)
assert junction(u, v) == ("a", "bABa", "a") and rho(u + v) == "aa"
assert inv(u) == "AbaBA" and junction(inv(u), v)[1] == "" and rho(inv(u) + v) == inv(u) + v and len(inv(u) + v) == 10
assert inv(v) == "AbABa" and junction(u, inv(v)) == ("abA", "Ba", "ABa") and rho(u + inv(v)) == "abAABa"
w = "abaBA"
for n in range(1, 9):
    assert rho(w * n) == "ab" + "a" * n + "BA" and len(rho(w * n)) == n + 4
print("instances: x.grp.free.reduced-words.04 ((a), (b), and (c) for n <= 8)")

# 05 (witnesses of (e) and (f); (a) to (c) on instances; the unit is not marked script)
R3 = reduced_words("ab", 3)
for x in R3:
    for y in R3:
        if not (x and y and y[0] == inv_letter(x[-1])):
            assert is_reduced(x + y)                                    # (a) on instances
        if rho(x + y) == "":
            assert y == inv(x)                                          # (c) on instances
for n in range(7):
    for w in words(L2, n):
        assert rho(inv(w)) == inv(rho(w))                               # (b) on instances


def exponent_sum(w, x):
    return w.count(x) - w.count(x.upper())


w = "abAB"
assert all(exponent_sum(w, x) == 0 for x in "ab") and rho(w) == w != ""      # (e) witness
assert rho("ab" + "A") == "abA" and len(rho("abA")) == 3 and rho("A" + "ab") == "b"   # (f) witness
print("instances: x.grp.free.reduced-words.05 (witnesses of (e) and (f); (a), (c) on pairs of length <= 3, (b) to length 6)")

# 06 (the witness of (a); (b) and (c) on instances; the unit is not marked script)
u, v = "aba", "ABAb"
assert is_reduced(u) and is_reduced(v) and rho(u + v) == "b"
for x in reduced_words("ab", 3):
    if len(x) == 3:
        for y in reduced_words("ab", 3):
            if len(y) == 3:
                assert len(rho(x + y)) != 3                             # (b)
for x in reduced_words("ab", 6):
    if x:
        assert len(rho(x + x)) >= len(x) + 1                            # (c) on instances
print("instances: x.grp.free.reduced-words.06 (witness of (a); (b) for two symbols; (c) to length 6)")

# 10 (instances; the unit is marked none)
SYS = {"i": [("ab", "ba")], "ii": [("aa", "b"), ("bb", "a")], "iv": [("aba", "b")]}
assert rewrites("aaa", SYS["ii"]) == ["ba", "ab"] and not rewrites("ba", SYS["ii"]) and not rewrites("ab", SYS["ii"])
assert sorted(rewrites("ababa", SYS["iv"])) == ["abb", "bba"]
assert not rewrites("abb", SYS["iv"]) and not rewrites("bba", SYS["iv"])
for n in range(7):
    for w in words("ab", n):
        assert irreducible_forms(w, SYS["i"]) == {"b" * w.count("b") + "a" * w.count("a")}
        if not rewrites(w, SYS["ii"]):
            assert "aa" not in w and "bb" not in w
print("instances: x.grp.free.reduced-words.10 (the overlaps and the forms of (i) to length 6)")

# 13 (the counterexample; the closure claims on instances; the unit is not marked script)
assert junction("aba", "Aba") == ("ab", "a", "ba") and rho("aba" + "Aba") == "abba"
RE = [x for x in reduced_words("ab", 4) if len(x) % 2 == 0]
for x in RE:
    assert len(inv(x)) % 2 == 0 and is_reduced(inv(x))
    for y in RE:
        assert len(rho(x + y)) % 2 == 0
for x in reduced_words("ab", 6):
    if len(x) % 3 == 0:
        assert is_reduced(inv(x)) and len(inv(x)) == len(x)
print("instances: x.grp.free.reduced-words.13 (counterexample; closure for even length to 4, inverses for length divisible by 3 to 6)")

# 14: values in S_3 (maps of {1,2,3} as tuples (p(1), p(2), p(3)); (p q)(i) = p(q(i)))


def comp(p, q):
    return tuple(p[q[i] - 1] for i in range(3))


def pinv(p):
    out = [0, 0, 0]
    for i in range(3):
        out[p[i] - 1] = i + 1
    return tuple(out)


E = (1, 2, 3)
alpha, beta = (2, 1, 3), (2, 3, 1)       # (1 2) and (1 2 3)
assign = {"a": alpha, "b": beta, "A": pinv(alpha), "B": pinv(beta)}


def value(w):
    out = E
    for y in w:
        out = comp(out, assign[y])
    return out


assert pinv(beta) == (3, 1, 2)                                  # (1 3 2)
assert value("abA") == (3, 1, 2) != beta                       # (1 3 2): 1->3, 2->1, 3->2
assert value("abAB") == comp((3, 1, 2), (3, 1, 2)) == beta != E
for n in range(5):
    for w in words(L2, n):
        assert all(value(x) == value(w) for _, x in removals(w))   # the lemma, on instances only
# (c): a -> 1, b -> 0 in the integers under addition
zval = lambda w: w.count("a") - w.count("A")
assert zval("aa") == 2 and zval("AA") == -2
done("x.grp.free.reduced-words.14")

# 16 (instances; the unit is marked none)


def mmul(P, Q):
    return ((P[0][0] * Q[0][0] + P[0][1] * Q[1][0], P[0][0] * Q[0][1] + P[0][1] * Q[1][1]),
            (P[1][0] * Q[0][0] + P[1][1] * Q[1][0], P[1][0] * Q[0][1] + P[1][1] * Q[1][1]))


I2 = ((1, 0), (0, 1))


def mats(m):
    A, B = ((1, m), (0, 1)), ((1, 0), (m, 1))
    return {"a": A, "b": B, "A": ((1, -m), (0, 1)), "B": ((1, 0), (-m, 1))}


M2 = mats(2)


def mval(w, M):
    out = I2
    for y in w:
        out = mmul(out, M[y])
    return out


for k in range(-6, 7):
    word_a = "a" * k if k >= 0 else "A" * (-k)
    word_b = "b" * k if k >= 0 else "B" * (-k)
    assert mval(word_a, M2) == ((1, 2 * k), (0, 1)) and mval(word_b, M2) == ((1, 0), (2 * k, 1))
for w in reduced_words("ab", 8):
    if w:
        assert mval(w, M2) != I2
M1 = mats(1)
t = mval("aBa", M1)
assert t == ((0, 1), (-1, 0)) and mval("aBa" * 4, M1) == I2
assert rho("aBa" * 4) == "aBaaBaaBaaBa" and len(rho("aBa" * 4)) == 12
assert (1 + 1 * (-2), -2) == (-1, -2)
print("instances: x.grp.free.reduced-words.16 (powers for |k| <= 6, all reduced words of length <= 8, part (e))")

# 17 (instances; the unit is marked none)
BIC = [("ab", "")]
for n in range(8):
    for w in words("ab", n):
        f = irreducible_forms(w, BIC)
        assert len(f) == 1
        (t,) = f
        assert "ab" not in t and t == "b" * t.count("b") + "a" * t.count("a")
for m, n_, p, q in product(range(5), repeat=4):
    k = min(n_, p)
    assert irreducible_forms("b" * m + "a" * n_ + "b" * p + "a" * q, BIC) == {"b" * (m + p - k) + "a" * (n_ + q - k)}
assert irreducible_forms("ab", BIC) == {""} and irreducible_forms("ba", BIC) == {"ba"}
BOTH = [("ab", ""), ("ba", "")]
assert irreducible_forms("aba", BOTH) == {"a"} and irreducible_forms("bab", BOTH) == {"b"}
for n in range(8):
    for w in words("ab", n):
        d = w.count("a") - w.count("b")
        assert irreducible_forms(w, BOTH) == {"a" * d if d >= 0 else "b" * (-d)}
for m, p in product(range(5), repeat=2):
    prod_mp = irreducible_forms("b" * m + "a" * m + "b" * p + "a" * p, BIC)
    assert prod_mp == {"b" * max(m, p) + "a" * max(m, p)}
print("instances: x.grp.free.reduced-words.17 (forms to length 7, products for exponents <= 4)")
