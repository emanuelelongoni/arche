"""Checks of the concrete claims in 08-von-dyck.md.

Run from the cluster directory: python3 checks/von_dyck.py
Plain Python; no third-party package is needed.

Conventions, as in the lesson:
- Permutations compose right to left: (p q)(i) = p(q(i)). Points are numbered from 1.
- A word is a string: a lower-case letter is a generator, the upper-case letter its inverse,
  so "baBa" is b a b^-1 a.
- The order of a finite presented group is found by a small Todd-Coxeter (HLT) coset
  enumeration over the trivial subgroup.
"""
from itertools import product
from math import gcd


def done(unit, note=""):
    print("ok", unit + (" " + note if note else ""))


# ---------------------------------------------------------------------------
# Coset enumeration


def order(gens, relators, limit=60000):
    """Order of <gens | relators>, by HLT coset enumeration over the trivial subgroup."""
    letters = list(gens) + [g.upper() for g in gens]
    inv = {g: g.upper() for g in gens}
    inv.update({g.upper(): g for g in gens})
    col = {x: i for i, x in enumerate(letters)}
    table = [[None] * len(letters)]
    parent = [0]
    rels = [r for r in relators if r]
    rels = rels + [r[i:] + r[:i] for r in rels for i in range(1, len(r))]
    rels = rels + ["".join(inv[x] for x in reversed(r)) for r in rels]

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    def new_coset(c, x):
        if len(table) >= limit:
            raise OverflowError("coset limit reached")
        d = len(table)
        table.append([None] * len(letters))
        parent.append(d)
        table[c][col[x]] = d
        table[d][col[inv[x]]] = c

    def coincidence(a, b):
        queue = [(a, b)]
        while queue:
            a, b = queue.pop()
            a, b = find(a), find(b)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            parent[b] = a
            for i, x in enumerate(letters):
                d = table[b][i]
                if d is None:
                    continue
                table[b][i] = None
                j = col[inv[x]]
                d = find(d)
                if table[d][j] is not None and find(table[d][j]) == b:
                    table[d][j] = None
                if table[a][i] is not None:
                    queue.append((find(table[a][i]), d))
                else:
                    table[a][i] = d
                    if table[d][j] is not None:
                        queue.append((find(table[d][j]), a))
                    else:
                        table[d][j] = a

    def scan_and_fill(c, w):
        f, b, i, j = c, c, 0, len(w) - 1
        while True:
            while i <= j and table[f][col[w[i]]] is not None:
                f = find(table[f][col[w[i]]])
                i += 1
            if i > j:
                if f != b:
                    coincidence(f, b)
                return
            while j >= i and table[b][col[inv[w[j]]]] is not None:
                b = find(table[b][col[inv[w[j]]]])
                j -= 1
            if j < i:
                coincidence(f, b)
                return
            if i == j:
                table[f][col[w[i]]] = b
                table[b][col[inv[w[i]]]] = f
                return
            new_coset(f, w[i])

    c = 0
    while c < len(table):
        if find(c) == c:
            for r in rels:
                if find(c) != c:
                    break
                scan_and_fill(c, r)
            if find(c) == c:
                for x in letters:
                    if table[c][col[x]] is None:
                        new_coset(c, x)
        c += 1
    return sum(1 for c in range(len(table)) if find(c) == c)


# sanity checks of the enumerator on groups whose orders are known independently
assert order("ab", ["aa", "bb", "ababab"]) == 6
assert order("abc", ["aa", "bb", "cc", "ababab", "bcbcbc", "acac"]) == 24
assert order("a", ["a" * 7]) == 7


# ---------------------------------------------------------------------------
# Finite groups as closures under a multiplication


class Group:
    def __init__(self, gens, mul, identity):
        self.mul, self.e = mul, identity
        elts, frontier, seen = [identity], [identity], {identity}
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = mul(g, x)
                if y not in seen:
                    seen.add(y)
                    elts.append(y)
                    frontier.append(y)
        self.elts = elts

    def __len__(self):
        return len(self.elts)

    def inv(self, x):
        return next(y for y in self.elts if self.mul(x, y) == self.e)

    def pow(self, x, k):
        if k < 0:
            x, k = self.inv(x), -k
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def generated(self, xs):
        return Group(list(xs) or [self.e], self.mul, self.e)

    def generates(self, xs):
        return len(self.generated(xs)) == len(self)

    def abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elts for y in self.elts)

    def value(self, word, assignment):
        """Value of a word (string) when the generator g goes to assignment[g]."""
        out = self.e
        for ch in word:
            x = assignment[ch.lower()]
            out = self.mul(out, x if ch.islower() else self.inv(x))
        return out

    def solutions(self, gens, relators):
        """All assignments of gens in self under which every relator has value e."""
        return [t for t in product(self.elts, repeat=len(gens))
                if all(self.value(r, dict(zip(gens, t))) == self.e for r in relators)]

    def classes(self):
        seen, out = set(), []
        for x in self.elts:
            if x in seen:
                continue
            cl = {self.mul(self.mul(g, x), self.inv(g)) for g in self.elts}
            seen |= cl
            out.append(cl)
        return out


def compose(p, q):
    """p after q, on tuples indexed from 0."""
    return tuple(p[i] for i in q)


def perm(n, *cycles):
    """The permutation of 1..n with the given cycles, as a tuple indexed from 0."""
    img = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            img[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def sym(n, *gens):
    return Group(list(gens), compose, tuple(range(n)))


S3 = sym(3, perm(3, (1, 2, 3)), perm(3, (1, 2)))
S4 = sym(4, perm(4, (1, 2, 3, 4)), perm(4, (1, 2)))
assert len(S3) == 6 and len(S4) == 24


def dihedral(n):
    """D_n as permutations of the vertices 1..n (n >= 3): rho = (1 2 ... n), sigma fixes 1."""
    rho = perm(n, tuple(range(1, n + 1)))
    sigma = tuple((-i) % n for i in range(n))
    return sym(n, rho, sigma), rho, sigma


D4, rho4, sigma4 = dihedral(4)
assert len(D4) == 8


def cyclic(n):
    return Group([1 % n], lambda x, y: (x + y) % n, 0)


C2, C4 = cyclic(2), cyclic(4)


def direct(G, H):
    return Group([(g, H.e) for g in G.elts] + [(G.e, h) for h in H.elts],
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e))


V4 = direct(C2, C2)


def mat_mul(m, n):
    (a, b), (c, d) = m
    (p, q), (r, s) = n
    return ((a * p + b * r, a * q + b * s), (c * p + d * r, c * q + d * s))


I2 = ((1, 0), (0, 1))
A = ((1j, 0), (0, -1j))
B = ((0, 1), (-1, 0))
C = ((0, 1j), (1j, 0))
Q8 = Group([A, B], mat_mul, I2)
assert len(Q8) == 8 and mat_mul(A, B) == C


def neg(m):
    return tuple(tuple(-x for x in row) for row in m)


MINUS_I = neg(I2)

D4_REL = ["aaaa", "bb", "baba"]           # <r, s | r^4, s^2, srsr> with r = a, s = b
Q8_REL = ["aaaa", "aaBB", "baBa"]         # <a, b | a^4, a^2 b^-2, b a b^-1 a>


# --- grp.free.pair-maps-out-of-c6-and-d4 -------------------------------------------------
assert order("a", ["a" * 6]) == 6
assert len([g for g in S3.elts if S3.pow(g, 6) == S3.e]) == 6
assert [k for k in range(4) if (6 * k) % 4 == 0] == [0, 2]
assert C4.pow(1, 6) == 2                    # x^6 = x^2, not e
assert order("rs", ["rrrr", "ss", "srsr"]) == 8
t1, t2, t3 = perm(3, (2, 3)), perm(3, (1, 3)), perm(3, (1, 2))
e3 = S3.e
pairs = {(e3, e3), (e3, t1), (e3, t2), (e3, t3), (t1, e3), (t2, e3), (t3, e3), (t1, t1), (t2, t2), (t3, t3)}
sols = S3.solutions("rs", ["rrrr", "ss", "srsr"])
assert set(sols) == pairs and len(sols) == 10
# each of the ten pairs really defines a homomorphism D_4 -> S_3: send rho^i sigma^j to alpha^i beta^j
for alpha, beta in sols:
    f = {}
    for i in range(4):
        for j in range(2):
            f[D4.mul(D4.pow(rho4, i), D4.pow(sigma4, j))] = S3.mul(S3.pow(alpha, i), S3.pow(beta, j))
    assert len(f) == 8
    assert all(f[D4.mul(x, y)] == S3.mul(f[x], f[y]) for x in D4.elts for y in D4.elts)
# relations of D_4 that were never checked: (rs)^2 = e and r^2 s = s r^2
assert D4.value("rsrs", {"r": rho4, "s": sigma4}) == D4.e
assert D4.value("rrs", {"r": rho4, "s": sigma4}) == D4.value("srr", {"r": rho4, "s": sigma4})
done("grp.free.pair-maps-out-of-c6-and-d4")


# --- grp.free.cyclic-and-abelian-presentations (instances only) ---------------------------
for n in range(1, 13):
    assert order("a", ["a" * n]) == n
for m in range(1, 7):
    for n in range(1, 7):
        assert order("ab", ["a" * m, "b" * n, "abAB"]) == m * n
done("grp.free.cyclic-and-abelian-presentations", "(instances n <= 12 and m, n <= 6 only)")


# --- grp.free.dihedral-presentation (instances only) --------------------------------------
for n in range(1, 13):
    assert order("rs", ["r" * n, "ss", "srsr"]) == 2 * n
    assert order("uv", ["uu", "vv", "uv" * n]) == 2 * n
for n in range(3, 13):
    Dn, rho, sigma = dihedral(n)
    asg = {"r": rho, "s": sigma}
    assert all(Dn.value(w, asg) == Dn.e for w in ["r" * n, "ss", "srsr"])
    vals = {Dn.value("s" * j + "r" * k, asg) for j in range(2) for k in range(n)}
    assert len(vals) == 2 * n
    sr = Dn.mul(sigma, rho)
    asg2 = {"u": sigma, "v": sr}
    assert all(Dn.value(w, asg2) == Dn.e for w in ["uu", "vv", "uv" * n])
    assert Dn.mul(sigma, sr) == rho and Dn.order(rho) == n
done("grp.free.dihedral-presentation", "(instances n <= 12 only)")


# --- grp.free.quaternion-presentation ---------------------------------------------------
asgQ = {"a": A, "b": B}
assert all(Q8.value(w, asgQ) == I2 for w in Q8_REL)
assert order("ab", Q8_REL) == 8
assert len({Q8.value("a" * i + "b" * j, asgQ) for i in range(4) for j in range(2)}) == 8
REL2 = ["aaBB", "bbBABA"]                   # a^2 b^-2, b^2 (ab)^-2
assert all(Q8.value(w, asgQ) == I2 for w in REL2)
assert order("ab", REL2) == 8
assert Q8.generates([A, B])
done("grp.free.quaternion-presentation")

# --- grp.free.quaternion-presentation.proof-model-by-matrices -------------------------------
assert mat_mul(A, A) == MINUS_I and mat_mul(B, B) == MINUS_I and mat_mul(C, C) == MINUS_I
assert mat_mul(B, A) == neg(mat_mul(A, B)) and mat_mul(A, neg(A)) == I2
done("grp.free.quaternion-presentation.proof-model-by-matrices", "(the matrix identities only)")

# --- grp.free.quaternion-presentation.proof-act-on-the-normal-forms --------------------------
P = [(i, j) for i in range(4) for j in range(2)]            # (i, j) is the symbol a^i b^j
idx = {p: k for k, p in enumerate(P)}
alpha = tuple(idx[((i + 1) % 4, j)] for (i, j) in P)
beta = tuple(idx[((-i) % 4, 1)] if j == 0 else idx[((2 - i) % 4, 0)] for (i, j) in P)
SymP = Group([alpha, beta], compose, tuple(range(8)))
asgP = {"a": alpha, "b": beta}
assert all(SymP.value(w, asgP) == SymP.e for w in Q8_REL)
assert SymP.pow(beta, 2) == SymP.pow(alpha, 2) and SymP.pow(beta, 4) == SymP.e
assert SymP.mul(beta, alpha) == SymP.mul(SymP.inv(alpha), beta)
for (i, j) in P:                     # alpha^i beta^j carries a^0 to a^i b^j
    assert SymP.value("a" * i + "b" * j, asgP)[idx[(0, 0)]] == idx[(i, j)]
assert len(SymP) == 8
# true left multiplication in Q_8: b a^i b^j has normal form beta(a^i b^j)
for (i, j) in P:
    lhs = Q8.mul(B, Q8.value("a" * i + "b" * j, asgQ))
    k, l = P[beta[idx[(i, j)]]]
    assert lhs == Q8.value("a" * k + "b" * l, asgQ)
# with c = ab: c^2 = a^2 = b^2 and abc = c^2 in the permutation model
c_ = SymP.mul(alpha, beta)
assert SymP.pow(c_, 2) == SymP.pow(alpha, 2) == SymP.pow(beta, 2)
assert SymP.mul(SymP.mul(alpha, beta), c_) == SymP.pow(c_, 2)
# the bijection alpha^i beta^j -> A^i B^j carries products to products (a ~> A, b ~> B)
iso = {SymP.value("a" * i + "b" * j, asgP): Q8.value("a" * i + "b" * j, asgQ) for (i, j) in P}
assert len(iso) == 8 and len(set(iso.values())) == 8
assert all(iso[SymP.mul(g, h)] == Q8.mul(iso[g], iso[h]) for g in iso for h in iso)
assert iso[alpha] == A and iso[beta] == B
done("grp.free.quaternion-presentation.proof-act-on-the-normal-forms")


# --- grp.free.metacyclic-presentation (instances only) -------------------------------------
for m in range(1, 13):
    for n in range(1, 6):
        for t in range(m):
            d = gcd(m, t ** n - 1)
            assert order("ab", ["a" * m, "b" * n, "baB" + "A" * t]) == n * d, (m, n, t)
            assert (n * d == m * n) == (pow(t, n, m) == 1 % m)
done("grp.free.metacyclic-presentation", "(instances m <= 12, n <= 5, 0 <= t < m only)")


# --- grp.free.eg-homs-out-of-a-cyclic-presentation (counts; the gcd formula on instances) ----
assert len([g for g in S3.elts if S3.pow(g, 4) == S3.e]) == 4
assert len([g for g in S3.elts if S3.pow(g, 6) == S3.e]) == 6
for m in range(1, 21):
    Cm = cyclic(m)
    for n in range(1, 21):
        assert len([g for g in Cm.elts if Cm.pow(g, n) == Cm.e]) == gcd(m, n)
done("grp.free.eg-homs-out-of-a-cyclic-presentation", "(the gcd formula for m, n <= 20 only)")


# --- grp.free.eg-homs-out-of-d4 ------------------------------------------------------------
assert len(C2.solutions("ab", D4_REL)) == 4
assert len(V4.solutions("ab", D4_REL)) == 16
endo = D4.solutions("ab", D4_REL)
assert len(endo) == 36
squares_e = [x for x in D4.elts if D4.mul(x, x) == D4.e]
assert len(squares_e) == 6
auts = [(x, y) for x, y in endo if D4.generates([x, y])]
assert len(auts) == 8
reflections = [x for x in squares_e if x not in (D4.e, D4.pow(rho4, 2))]
assert set(auts) == {(x, y) for x in (rho4, D4.pow(rho4, 3)) for y in reflections}
done("grp.free.eg-homs-out-of-d4")


# --- grp.free.eg-an-assignment-that-does-not-extend ----------------------------------------
c123, c12 = perm(3, (1, 2, 3)), perm(3, (1, 2))
asg = {"r": c123, "s": c12}
assert S3.value("ss", asg) == e3 and S3.mul(c12, c123) == perm(3, (2, 3)) and S3.value("srsr", asg) == e3
assert S3.value("rrrr", asg) == c123 != e3
assert all(S3.value(w, asg) == e3 for w in ["rrr", "ss", "srsr"])
assert all(S3.order(x) <= 2 and S3.order(y) <= 2 for x, y in sols)    # no 3-cycle in any image
done("grp.free.eg-an-assignment-that-does-not-extend")


# --- grp.free.eg-metacyclic-presentations --------------------------------------------------
def G(m, n, t):
    return order("ab", ["a" * m, "b" * n, "baB" + "A" * (t % m)])


def affine(p, u, c):
    """The map x -> u x + c of Z/p as a tuple."""
    return tuple((u * x + c) % p for x in range(p))


assert G(7, 3, 2) == 21 and G(5, 4, 2) == 20
for p, n, u in ((7, 3, 2), (5, 4, 2)):
    Aff = Group([affine(p, 1, 1), affine(p, u, 0)], compose, tuple(range(p)))
    assert len(Aff) == p * n and not Aff.abelian()
    assert all(Aff.value(w, {"a": affine(p, 1, 1), "b": affine(p, u, 0)}) == Aff.e
               for w in ["a" * p, "b" * n, "baB" + "A" * u])
    assert Aff.mul(Aff.mul(affine(p, u, 0), affine(p, 1, 1)), Aff.inv(affine(p, u, 0))) == affine(p, 1, 2)
# Z/7: the 21 maps x -> 2^j x + k are different, closed under composition, and each is
# (x -> x + 1)^k after (x -> 2x)^j; they are the group the two maps generate
maps21 = {affine(7, pow(2, j), k) for j in range(3) for k in range(7)}
assert len(maps21) == 21 and pow(2, 3, 7) == 1
assert all(compose(f, g) in maps21 for f in maps21 for g in maps21)
Aff21 = Group([affine(7, 1, 1), affine(7, 2, 0)], compose, tuple(range(7)))
assert set(Aff21.elts) == maps21
assert all(compose(Aff21.pow(affine(7, 1, 1), k), Aff21.pow(affine(7, 2, 0), j)) == affine(7, pow(2, j), k)
           for j in range(3) for k in range(7))
assert [pow(2, k, 5) for k in range(1, 5)] == [2, 4, 3, 1]      # 2 has order 4 mod 5
assert len(Group([affine(5, 1, 1), affine(5, 2, 0)], compose, tuple(range(5)))) == 20
# t = 4: in G(7, 3, 4) replace b by b^2; b^2 a b^-2 = a^16 = a^2, and b = (b^2)^2
assert pow(4, 2, 7) == 2 and 16 % 7 == 2 and pow(2, 2, 3) == 1
assert order("ab", ["a" * 7, "bbb", "bbaBBAA", "baBAAAA"]) == 21   # adding b^2 a b^-2 = a^2 changes nothing
Aff7 = Group([affine(7, 1, 1), affine(7, 4, 0)], compose, tuple(range(7)))
b4 = affine(7, 4, 0)
assert Aff7.mul(b4, b4) == affine(7, 2, 0)
assert all(Aff7.value(w, {"a": affine(7, 1, 1), "b": Aff7.mul(b4, b4)}) == Aff7.e
           for w in ["a" * 7, "bbb", "baBAA"])
assert Aff7.generates([affine(7, 1, 1), Aff7.mul(b4, b4)]) and len(Aff7) == 21
assert [pow(t, 3, 7) for t in range(7)] == [0, 1, 1, 6, 1, 6, 6]
assert [G(7, 3, t) for t in range(7)] == [3, 21, 21, 3, 21, 3, 3]
C21 = cyclic(21)                                    # t = 1: C_7 x C_3 is cyclic
assert C21.order(3) == 7 and C21.order(7) == 3
assert gcd(7, 26) == 1 and pow(3, 3) == 27
assert G(9, 2, 2) == 6 and G(9, 2, 8) == 18
D3, rho3, sigma3 = dihedral(3)
assert all(D3.value(w, {"a": rho3, "b": sigma3}) == D3.e for w in ["a" * 9, "bb", "baBAA"])
D9, rho9, sigma9 = dihedral(9)
assert all(D9.value(w, {"a": rho9, "b": sigma9}) == D9.e for w in ["a" * 9, "bb", "baB" + "A" * 8])
assert len(D9) == 18
done("grp.free.eg-metacyclic-presentations")


# --- grp.free.eg-largest-abelian-quotients (D_n on instances; Q_8 in full) ------------------
for n in range(1, 13):
    g = gcd(n, 2)
    rels = ["r" * n, "ss", "srsr", "rsRS"]
    assert order("rs", rels) == 2 * g
    assert order("rs", rels + ["rr"]) == 2 * g          # exponent 2: C_2 or V_4
qrels = Q8_REL + ["abAB"]
assert order("ab", qrels) == 4 and order("ab", qrels + ["aa", "bb"]) == 4
assert all(V4.value(w, {"a": (1, 0), "b": (0, 1)}) == V4.e for w in qrels)
done("grp.free.eg-largest-abelian-quotients", "(D_n for n <= 12 only)")


# --- grp.free.false-any-map-on-generators-extends ------------------------------------------
assert 1 + 1 != 0 and order("a", ["aa"]) == 2
done("grp.free.false-any-map-on-generators-extends")

# --- grp.free.false-relations-hold-implies-isomorphism ------------------------------------
assert order("a", ["aaaa"]) == 4 and C2.pow(1, 4) == 0 and len(C2) == 2
assert order("a", ["aaa"]) == 3 and S3.pow(c123, 3) == e3 and len(S3.generated([c123])) == 3
done("grp.free.false-relations-hold-implies-isomorphism")

# --- grp.free.false-order-is-the-product-of-exponents -------------------------------------
assert G(3, 3, 2) == 3 and G(5, 2, 2) == 2 and G(9, 2, 2) == 6
assert pow(2, 3, 3) != 1 and pow(2, 2, 5) != 1 and pow(2, 2, 9) != 1
done("grp.free.false-order-is-the-product-of-exponents")

# --- grp.free.false-right-orders-of-generators-imply-injective -----------------------------
assert all(V4.value(w, {"a": (1, 0), "b": (0, 1)}) == V4.e for w in ["aa", "bb"])
assert order("uv", ["uu", "vv", "uv" * 6]) == 12
asg = {"u": sigma3, "v": D3.mul(sigma3, rho3)}
assert all(D3.value(w, asg) == D3.e for w in ["uu", "vv", "uv" * 6])
assert D3.order(asg["u"]) == 2 and D3.order(asg["v"]) == 2 and D3.order(D3.value("uv", asg)) == 3
assert D3.generates([asg["u"], asg["v"]]) and len(D3) == 6
# in D_6 itself (u = sigma, v = sigma rho), the kernel of the map is {e, (uv)^3}
D6, rho6, sigma6 = dihedral(6)
a6 = {"u": sigma6, "v": D6.mul(sigma6, rho6)}
assert D6.value("uvuvuv", a6) == D6.pow(rho6, 3) != D6.e
assert D3.value("uvuvuv", asg) == D3.e
done("grp.free.false-right-orders-of-generators-imply-injective", "(the infinite witness is cited)")

# --- grp.free.false-orders-dividing-the-exponents-suffice ----------------------------------
x, y = perm(3, (1, 2)), perm(3, (1, 3))
assert S3.mul(y, x) == c123 and S3.value("srsr", {"r": x, "s": y}) != e3
assert (x, y) not in set(sols)
done("grp.free.false-orders-dividing-the-exponents-suffice")


# --- x.grp.free.von-dyck.01 ------------------------------------------------------------------
def extends(H, gens, rels, images):
    return all(H.value(w, dict(zip(gens, images))) == H.e for w in rels)


assert extends(C4, "a", ["a" * 6], [2]) and len(C4.generated([2])) == 2
assert not extends(C4, "a", ["a" * 6], [1])
assert extends(S3, "rs", ["rrr", "ss", "srsr"], [c123, c12]) and S3.generates([c123, c12])
assert not extends(S3, "rs", ["rrr", "ss", "srsr"], [c12, perm(3, (1, 3))])
c132 = perm(3, (1, 3, 2))
assert extends(S3, "ab", ["abAB"], [c123, c132]) and len(S3.generated([c123, c132])) == 3
assert not extends(D4, "ab", Q8_REL, [rho4, sigma4])
u_, v_ = perm(4, (1, 3)), perm(4, (1, 2), (3, 4))
assert S4.mul(u_, v_) == perm(4, (1, 2, 3, 4))
assert extends(S4, "uv", ["uu", "vv", "uvuvuvuv"], [u_, v_]) and len(S4.generated([u_, v_])) == 8
done("x.grp.free.von-dyck.01")

# --- x.grp.free.von-dyck.02 ------------------------------------------------------------------
assert len(S4.solutions("a", ["a" * 6])) == 18
assert sorted(S4.order(g) for g in S4.elts).count(4) == 6
assert len(S3.solutions("ab", Q8_REL)) == 10
assert len(D4.solutions("ab", Q8_REL)) == 28
done("x.grp.free.von-dyck.02")

# --- x.grp.free.von-dyck.03 ------------------------------------------------------------------
for (m, n, t), o in {(7, 3, 2): 21, (7, 3, 3): 3, (10, 4, 3): 40, (9, 3, 4): 27, (8, 2, 2): 2,
                     (6, 4, 5): 24}.items():
    assert G(m, n, t) == o == n * gcd(m, t ** n - 1)
assert order("ab", ["a" * 10, "bbbb", "baBAAA", "abAB"]) < 40        # (c) is not abelian
assert order("ab", ["a" * 9, "bbb", "baBAAAA", "abAB"]) < 27         # (d) is not abelian
assert order("ab", ["a" * 6, "bbbb", "baBAAAAA", "abbABB"]) == 24     # (f): b^2 commutes with a
done("x.grp.free.von-dyck.03")

# --- x.grp.free.von-dyck.04 (instances) ------------------------------------------------------
assert order("ab", ["aa", "bb", "ababab"]) == 6
assert order("a", ["aaaa", "a" * 6]) == 2
C4xC6 = direct(cyclic(4), cyclic(6))
assert len(C4xC6) == 24 and max(C4xC6.order(g) for g in C4xC6.elts) == 12
assert order("ab", ["aaaa", "b" * 6, "abAB"]) == 24
done("x.grp.free.von-dyck.04", "(parts (a), (b), (c) only)")

# --- x.grp.free.von-dyck.05 (part (a), and part (b) on instances) -------------------------
assert extends(D4, "ab", D4_REL, [rho4, sigma4]) and not extends(D4, "ab", Q8_REL, [rho4, sigma4])
C8 = cyclic(8)
assert order("ab", ["a" * 8, "b"]) == 8 and order("ab", ["aaaa", "bb", "abAB"]) == 8
assert extends(C8, "ab", ["a" * 8, "b"], [1, 0]) and not extends(C8, "ab", ["aaaa", "bb", "abAB"], [1, 0])
for H in (C2, C4, V4, C8, direct(C2, C4), direct(C4, C4), direct(V4, C2)):
    s1 = set(H.solutions("ab", D4_REL))
    s2 = set(H.solutions("ab", Q8_REL))
    s3 = set(H.solutions("ab", ["aa", "bb", "abababab"]))   # D_4 as <a, b | a^2, b^2, (ab)^4>
    two_torsion = {(p, q) for p in H.elts for q in H.elts if H.mul(p, p) == H.e and H.mul(q, q) == H.e}
    assert s1 == s2 == s3 == two_torsion
done("x.grp.free.von-dyck.05", "(part (a); part (b) for seven abelian targets and three presentations)")

# --- x.grp.free.von-dyck.06 (instances) ------------------------------------------------------
for n in range(3, 16):
    assert order("ab", ["aa", "bb", "ab" * n]) == 2 * n
    al = tuple((-x) % n for x in range(n))
    be = tuple((1 - x) % n for x in range(n))
    M = Group([al, be], compose, tuple(range(n)))
    assert len(M) == 2 * n and M.order(compose(al, be)) == n
    vals = {M.value("ab" * k + "a" * j, {"a": al, "b": be}) for k in range(n) for j in range(2)}
    assert len(vals) == 2 * n
done("x.grp.free.von-dyck.06", "(instances 3 <= n <= 15 only)")

# --- x.grp.free.von-dyck.07 (instances) ------------------------------------------------------
def phi(m):
    return sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)


for m in range(3, 8):
    Dm, rm, sm = dihedral(m)
    for n in range(3, 15):
        epi = [p for p in Dm.solutions("rs", ["r" * n, "ss", "srsr"]) if Dm.generates(list(p))]
        assert len(epi) == (m * phi(m) if n % m == 0 else 0), (m, n)
done("x.grp.free.von-dyck.07", "(instances 3 <= m <= 7, 3 <= n <= 14 only)")

# --- x.grp.free.von-dyck.09 ------------------------------------------------------------------
assert order("ab", ["a" * 8, "bb", "baBAA"]) == 2
assert extends(C2, "ab", ["a" * 8, "bb", "baBAA"], [0, 1])
done("x.grp.free.von-dyck.09")

# --- x.grp.free.von-dyck.10 ------------------------------------------------------------------
assert order("ab", ["aaa", "bb", "abab"]) == 6
al, be = c123, c12
assert S3.pow(al, 3) == e3 and S3.mul(be, be) == e3 and S3.mul(al, be) == perm(3, (1, 3))
assert S3.generates([al, be])
done("x.grp.free.von-dyck.10")

# --- x.grp.free.von-dyck.11 ------------------------------------------------------------------
assert len([p for p in Q8.solutions("ab", Q8_REL) if Q8.generates(list(p))]) == 24
D5, r5, s5 = dihedral(5)
assert all(D5.order(D5.pow(r5, k)) == 5 for k in range(1, 5))
assert len([p for p in D5.solutions("rs", ["r" * 5, "ss", "srsr"]) if D5.generates(list(p))]) == 20
done("x.grp.free.von-dyck.11")

# --- x.grp.free.von-dyck.12 ------------------------------------------------------------------
G1 = ["a" * 6, "bb", "baba"]
G2 = ["a" * 6, "aaaBB", "baBa"]
assert order("ab", G1) == 12 and order("ab", G2) == 12
assert order("ab", G1 + ["abAB"]) == 4 and order("ab", G1 + ["abAB", "aa", "bb"]) == 4      # V_4
assert order("ab", G2 + ["abAB"]) == 4 and order("ab", G2 + ["abAB", "bb"]) == 2            # C_4
C4_ = cyclic(4)
assert extends(C4_, "ab", G2 + ["abAB"], [2, 1])
done("x.grp.free.von-dyck.12")

# --- x.grp.free.von-dyck.13 ------------------------------------------------------------------
assert order("abc", ["aaBB", "bbCC", "ccCBA"]) == 8
asg3 = {"a": A, "b": B, "c": C}
assert all(Q8.value(w, asg3) == I2 for w in ["aaBB", "bbCC", "ccCBA"])
assert order("ab", ["aaBB", "aaBABA", "aaaa", "baBa"]) == 8     # the derived relators add nothing
done("x.grp.free.von-dyck.13")

# --- x.grp.free.von-dyck.14 ------------------------------------------------------------------
assert order("xy", ["xyxY", "yxyX"]) == 8
assert mat_mul(mat_mul(A, B), A) == B and mat_mul(mat_mul(B, A), B) == A
assert order("xy", ["xyxY", "yxyX", "xxxx", "xxYY", "yxYx"]) == 8
done("x.grp.free.von-dyck.14")

# --- x.grp.free.von-dyck.15 (instances) ------------------------------------------------------
table = [len(S3.solutions("rs", ["r" * n, "ss", "srsr"])) for n in range(1, 7)]
assert table == [4, 10, 10, 10, 4, 16]
for n in range(1, 25):
    sol = S3.solutions("rs", ["r" * n, "ss", "srsr"])
    assert len(sol) == 4 + 6 * (n % 2 == 0) + 6 * (n % 3 == 0)
    assert len([p for p in sol if S3.generates(list(p))]) == (6 if n % 3 == 0 else 0)


def dihedral_pairs(m):
    """D_m for every m >= 1 as pairs (j, k) standing for sigma^j rho^k."""
    return Group([(0, 1 % m), (1, 0)],
                 lambda x, y: ((x[0] + y[0]) % 2, ((-1) ** y[0] * x[1] + y[1]) % m), (0, 0))


# "What else a reader might find": |Hom(D_n, D_m)| = m gcd(n, m) + gcd(n, m, 2) gcd(m, 2)
# + 2m gcd(m, 2) [2 | n], checked for n <= 24 and m <= 12, with the three parts counted apart
hom_count = {}
for m in range(1, 13):
    Dm = dihedral_pairs(m)
    assert len(Dm) == 2 * m
    rot = lambda x: x[0] == 0
    for n in range(1, 25):
        sol = Dm.solutions("rs", ["r" * n, "ss", "srsr"])
        hom_count[n, m] = len(sol)
        assert len([p for p in sol if rot(p[0]) and not rot(p[1])]) == m * gcd(n, m)
        assert len([p for p in sol if rot(p[0]) and rot(p[1])]) == gcd(gcd(n, m), 2) * gcd(m, 2)
        assert len([p for p in sol if not rot(p[0])]) == (2 * m * gcd(m, 2) if n % 2 == 0 else 0)
    if m == 3:
        assert [hom_count[n, 3] for n in range(1, 25)] == [4 + 6 * (n % 2 == 0) + 6 * (n % 3 == 0)
                                                          for n in range(1, 25)]
assert [hom_count[1, m] for m in range(1, 9)] == [2, 4, 4, 6, 6, 8, 8, 10]
assert hom_count[1, 3] == 4 and hom_count[1, 5] == 6
done("x.grp.free.von-dyck.15", "(instances n <= 24, and m <= 12 for D_m, only)")

# --- x.grp.free.von-dyck.16 (the formula on four groups) ------------------------------------
for H, k, total in ((S3, 3, 18), (S4, 5, 120), (Q8, 5, 40), (D4, 5, 40)):
    assert len(H.classes()) == k
    assert len(H.solutions("ab", ["abAB"])) == len(H) * k == total
done("x.grp.free.von-dyck.16", "(S_3, S_4, Q_8 and D_4 only)")
