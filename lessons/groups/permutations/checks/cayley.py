"""Checks of the concrete claims in 07-cayley.md.

Run from the cluster directory: python3 checks/cayley.py
Plain Python, no libraries. Points are numbered from 1, as in the lesson.

A permutation of the points 1, ..., n is a tuple p with p[i - 1] the image of i.
compose(s, t) is the lesson's product s t: apply t first, then s.
"""
from itertools import combinations, permutations, product
from math import comb, factorial, gcd


def done(unit):
    print("ok", unit)


# --- permutations -----------------------------------------------------------------

def compose(s, t):
    """The product s t: first t, then s."""
    return tuple(s[t[i] - 1] for i in range(len(t)))


def prod(*ps):
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = compose(p, out)
    return out


def ident(n):
    return tuple(range(1, n + 1))


def inverse(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x - 1] = i + 1
    return tuple(q)


def cyc(text, n):
    """Parse '(1 2 3)(4 5)' into a permutation of 1..n; '' or 'e' is the identity."""
    p = list(range(1, n + 1))
    text = text.strip()
    if text in ("", "e"):
        return tuple(p)
    for part in text.strip("()").split(")("):
        pts = [int(x) for x in part.split()]
        for a, b in zip(pts, pts[1:] + pts[:1]):
            p[a - 1] = b
    return tuple(p)


def cycles(p):
    seen, out = set(), []
    for i in range(1, len(p) + 1):
        if i in seen:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = p[j - 1]
        out.append(c)
    return out


def cycle_type(p):
    return sorted((len(c) for c in cycles(p)), reverse=True)


def sign(p):
    return (-1) ** (len(p) - len(cycles(p)))


def order(p):
    o, q = 1, p
    while q != ident(len(p)):
        q, o = compose(p, q), o + 1
    return o


def generate(gens, n):
    G = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = compose(s, g)
                if h not in G:
                    G.add(h)
                    new.append(h)
        frontier = new
    return G


def is_subgroup(S):
    S = set(S)
    return all(compose(a, b) in S for a in S for b in S)


# sanity of the convention: (1 2)(1 3) applies (1 3) first, so 1 -> 3 -> 3, 3 -> 1 -> 2, 2 -> 2 -> 1
assert compose(cyc("(1 2)", 3), cyc("(1 3)", 3)) == cyc("(1 3 2)", 3)
assert compose(cyc("(1 2)", 3), cyc("(1 3)", 3))[0] == 3


# --- abstract groups: (elements in label order, multiplication) -----------------------

def cyclic(n):
    return list(range(n)), lambda a, b: (a + b) % n


def dihedral(n):
    """(k, f) stands for r^k s^f; s r = r^-1 s. Label order: e, r, ..., r^(n-1), s, rs, ..., r^(n-1) s."""
    els = [(k, 0) for k in range(n)] + [(k, 1) for k in range(n)]
    return els, lambda a, b: ((a[0] + (-1) ** a[1] * b[0]) % n, (a[1] + b[1]) % 2)


def klein():
    """(x, y) with x, y in Z/2; label order (0,0), (1,0), (0,1), (1,1)."""
    return [(0, 0), (1, 0), (0, 1), (1, 1)], lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)


QUNIT = {("1", "1"): (1, "1"), ("1", "i"): (1, "i"), ("1", "j"): (1, "j"), ("1", "k"): (1, "k"),
         ("i", "1"): (1, "i"), ("i", "i"): (-1, "1"), ("i", "j"): (1, "k"), ("i", "k"): (-1, "j"),
         ("j", "1"): (1, "j"), ("j", "i"): (-1, "k"), ("j", "j"): (-1, "1"), ("j", "k"): (1, "i"),
         ("k", "1"): (1, "k"), ("k", "i"): (1, "j"), ("k", "j"): (-1, "i"), ("k", "k"): (-1, "1")}


def quaternion():
    """Label order 1, i, j, k, -1, -i, -j, -k."""
    els = [(1, u) for u in "1ijk"] + [(-1, u) for u in "1ijk"]

    def mul(a, b):
        s, u = QUNIT[(a[1], b[1])]
        return (a[0] * b[0] * s, u)
    return els, mul


def dicyclic3():
    """(k, f) stands for a^k x^f, a of order 6, x^2 = a^3, x a x^-1 = a^-1."""
    els = [(k, f) for f in (0, 1) for k in range(6)]

    def mul(p, q):
        k = (p[0] + (-1) ** p[1] * q[0]) % 6
        f = p[1] + q[1]
        if f == 2:
            k, f = (k + 3) % 6, 0
        return (k, f)
    return els, mul


def direct(A, B):
    (ea, ma), (eb, mb) = A, B
    return [(a, b) for a in ea for b in eb], lambda x, y: (ma(x[0], y[0]), mb(x[1], y[1]))


S3_LIST = [cyc(c, 3) for c in ["e", "(1 2 3)", "(1 3 2)", "(1 2)", "(1 3)", "(2 3)"]]
S3 = (S3_LIST, compose)
S4 = (sorted(permutations(range(1, 5))), compose)
A4 = (sorted(p for p in permutations(range(1, 5)) if sign(p) == 1), compose)


def lam(G, g):
    els, mul = G
    idx = {x: i + 1 for i, x in enumerate(els)}
    return tuple(idx[mul(g, x)] for x in els)


def rho(G, g):
    els, mul = G
    idx = {x: i + 1 for i, x in enumerate(els)}
    gi = inv_el(G, g)
    return tuple(idx[mul(x, gi)] for x in els)


def right_plain(G, g):
    els, mul = G
    idx = {x: i + 1 for i, x in enumerate(els)}
    return tuple(idx[mul(x, g)] for x in els)


def identity_el(G):
    els, mul = G
    return next(e for e in els if all(mul(e, x) == x for x in els))


def inv_el(G, g):
    els, mul = G
    e = identity_el(G)
    return next(h for h in els if mul(g, h) == e)


def el_order(G, g):
    els, mul = G
    e, x, k = identity_el(G), g, 1
    while x != e:
        x, k = mul(g, x), k + 1
    return k


def centre(G):
    els, mul = G
    return [z for z in els if all(mul(z, x) == mul(x, z) for x in els)]


GROUPS = {"C1": cyclic(1), "C2": cyclic(2), "C3": cyclic(3), "C4": cyclic(4), "V4": klein(), "C5": cyclic(5),
          "C6": cyclic(6), "S3": S3, "C7": cyclic(7), "C8": cyclic(8), "D4": dihedral(4), "Q8": quaternion(),
          "C2^3": direct(direct(cyclic(2), cyclic(2)), cyclic(2)), "C9": cyclic(9), "D5": dihedral(5),
          "C10": cyclic(10), "D7": dihedral(7), "C12": cyclic(12), "Dic3": dicyclic3(), "A4": A4,
          "C2xC6": direct(cyclic(2), cyclic(6)), "D6": dihedral(6), "C3xS3": direct(cyclic(3), S3)}

for name, G in GROUPS.items():
    els, mul = G
    assert all(mul(mul(a, b), c) == mul(a, mul(b, c)) for a in els for b in els for c in els), name


# --- grp.permutations.pair-cayley-tables-of-c4-and-v4 --------------------------------
C4, V4 = GROUPS["C4"], GROUPS["V4"]
assert [lam(C4, g) for g in C4[0]] == [cyc(c, 4) for c in ["e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)"]]
assert [lam(V4, g) for g in V4[0]] == [cyc(c, 4) for c in ["e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"]]
for G in (C4, V4):
    els, mul = G
    for g in els:
        for h in els:
            assert compose(lam(G, g), lam(G, h)) == lam(G, mul(g, h))
        L = lam(G, g)
        if g != identity_el(G):
            assert all(L[i] != i + 1 for i in range(4))
        assert set(cycle_type(L)) == {el_order(G, g)}
# the table of C_4 as rows
assert [[C4[1](g, x) + 1 for x in C4[0]] for g in C4[0]] == [[1, 2, 3, 4], [2, 3, 4, 1], [3, 4, 1, 2], [4, 1, 2, 3]]
assert [[V4[0].index(V4[1](g, x)) + 1 for x in V4[0]] for g in V4[0]] == [[1, 2, 3, 4], [2, 1, 4, 3], [3, 4, 1, 2], [4, 3, 2, 1]]
done("grp.permutations.pair-cayley-tables-of-c4-and-v4")

# --- grp.permutations.cayley, grp.permutations.regular-representation -----------------
for name, G in GROUPS.items():
    els, mul = G
    L = {g: lam(G, g) for g in els}
    R = {g: rho(G, g) for g in els}
    assert len(set(L.values())) == len(els), name          # injective
    assert len(set(R.values())) == len(els), name
    for g in els:
        for h in els:
            assert compose(L[g], L[h]) == L[mul(g, h)]
            assert compose(R[g], R[h]) == R[mul(g, h)]
    e = identity_el(G)
    assert all(L[g][els.index(e)] == els.index(g) + 1 for g in els)   # lambda(g) sends e to g
done("grp.permutations.cayley (for 23 groups of order at most 18)")
done("grp.permutations.regular-representation (lambda and rho are injective homomorphisms, same groups)")

# --- grp.permutations.regular-representations-centralise ------------------------------


def centraliser_in_sym(Sset, n):
    return {p for p in permutations(range(1, n + 1)) if all(compose(p, s) == compose(s, p) for s in Sset)}


for name in ("S3", "C4", "V4", "D4", "Q8"):
    G = GROUPS[name]
    els, mul = G
    n = len(els)
    Lset = {lam(G, g) for g in els}
    Rset = {rho(G, g) for g in els}
    assert all(compose(a, b) == compose(b, a) for a in Lset for b in Rset)
    assert centraliser_in_sym(Lset, n) == Rset, name
    assert centraliser_in_sym(Rset, n) == Lset, name
    idx = {x: i + 1 for i, x in enumerate(els)}
    iota = tuple(idx[inv_el(G, x)] for x in els)
    for g in els:
        assert prod(iota, lam(G, g), iota) == rho(G, g)
done("grp.permutations.regular-representations-centralise (S3, C4, V4, D4, Q8)")

# --- grp.permutations.cycle-type-of-a-translation -------------------------------------
for name, G in GROUPS.items():
    els, mul = G
    n = len(els)
    for g in els:
        m = el_order(G, g)
        L = lam(G, g)
        assert cycle_type(L) == [m] * (n // m), name
        assert sign(L) == (-1) ** ((m - 1) * (n // m))
        assert (sign(L) == -1) == (m % 2 == 0 and (n // m) % 2 == 1)
        if g != identity_el(G):
            assert all(L[i] != i + 1 for i in range(n))
        assert cycle_type(rho(G, g)) == [m] * (n // m)
        # the cycle through x is the right coset <g> x
        powers = [g]
        while powers[-1] != identity_el(G):
            powers.append(mul(g, powers[-1]))
        for x in els:
            coset = {els.index(mul(p, x)) + 1 for p in powers}
            cyc_x = next(set(c) for c in cycles(L) if els.index(x) + 1 in c)
            assert coset == cyc_x
done("grp.permutations.cycle-type-of-a-translation (every element of 23 groups)")

# --- grp.permutations.order-twice-odd -------------------------------------------------


def even_part(G):
    return [g for g in G[0] if sign(lam(G, g)) == 1]


def is_normal_subgroup(G, K):
    els, mul = G
    Ks = set(K)
    if not all(mul(a, b) in Ks for a in K for b in K):
        return False
    return all(mul(mul(g, k), inv_el(G, g)) in Ks for g in els for k in K)


def two_part(n):
    a = 0
    while n % 2 == 0:
        n, a = n // 2, a + 1
    return a, n


for name, G in GROUPS.items():
    n = len(G[0])
    a, m = two_part(n)
    if a == 0:
        assert len(even_part(G)) == n
        continue
    has_full = any(el_order(G, g) == 2 ** a for g in G[0])
    K = even_part(G)
    if has_full:
        assert len(K) == n // 2 and is_normal_subgroup(G, K), name
    else:
        assert len(K) == n, name
    if a == 1:
        assert has_full
done("grp.permutations.order-twice-odd (all groups of the list of even order)")

# --- grp.permutations.minimal-degree ---------------------------------------------------


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield []
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


def lcm_list(xs):
    out = 1
    for x in xs:
        out = out * x // gcd(out, x)
    return out


def element_orders_of_sn(n):
    return {lcm_list(p) for p in partitions(n)}


for q in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27):
    assert q in element_orders_of_sn(q)
    assert all(q not in element_orders_of_sn(k) for k in range(1, q))
done("grp.permutations.minimal-degree (cyclic groups of prime power order up to 27)")

# --- grp.permutations.embeds-in-alternating-and-linear-groups --------------------------


def pad(sig, n):
    """sigma in S_n to S_(n+2): multiply odd elements by (n+1 n+2)."""
    p = list(sig) + [n + 1, n + 2]
    if sign(sig) == -1:
        p[n], p[n + 1] = n + 2, n + 1
    return tuple(p)


def double(sig, n):
    return tuple(list(sig) + [x + n for x in sig])


def perm_matrix(sig):
    n = len(sig)
    return tuple(tuple(1 if sig[j] == i + 1 else 0 for j in range(n)) for i in range(n))


def matmul(A, B):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)) for i in range(n))


for n in (3, 4):
    Sn = list(permutations(range(1, n + 1)))
    for f, size in ((pad, n + 2), (double, 2 * n)):
        imgs = {s: f(s, n) for s in Sn}
        assert len(set(imgs.values())) == len(Sn)
        assert all(sign(v) == 1 for v in imgs.values())
        assert all(compose(imgs[s], imgs[t]) == imgs[compose(s, t)] for s in Sn for t in Sn)
        assert all(len(v) == size for v in imgs.values())
    M = {s: perm_matrix(s) for s in Sn}
    assert len(set(M.values())) == len(Sn)
    assert all(matmul(M[s], M[t]) == M[compose(s, t)] for s in Sn for t in Sn)
    # P_sigma e_i = e_sigma(i): column i of P_sigma has its 1 in row sigma(i)
    assert all(M[s][s[i] - 1][i] == 1 for s in Sn for i in range(n))
done("grp.permutations.embeds-in-alternating-and-linear-groups (S_3 and S_4, both proofs)")

# --- grp.permutations.coherent-table and grp.permutations.coherent-table-is-coset -------


def transition_sets(rows):
    """rows: arrangements, each a tuple of the elements of X = {1..k}; pi_ij = r_j r_i^-1."""
    return [frozenset(compose(rj, inverse(ri)) for rj in rows) for ri in rows]


def table_facts(rows):
    A = transition_sets(rows)
    coherent = len(set(A)) == 1
    some_sub = any(is_subgroup(a) for a in A)
    all_sub = all(is_subgroup(a) for a in A)
    k = len(rows[0])
    coset = any(is_subgroup(H) and len(H) == len(rows) and {compose(h, rows[0]) for h in H} == set(rows)
                for H in [A[0]])
    return coherent, some_sub, all_sub, coset


for k in (2, 3):
    arrs = list(permutations(range(1, k + 1)))
    for size in range(1, len(arrs) + 1):
        for rows in combinations(arrs, size):
            facts = table_facts(list(rows))
            assert len(set(facts)) == 1, rows
arrs4 = list(permutations(range(1, 5)))
count_coherent = {}
for size in (1, 2, 3, 4):
    c = 0
    for rows in combinations(arrs4, size):
        facts = table_facts(list(rows))
        assert len(set(facts)) == 1
        c += facts[0]
    count_coherent[size] = c
# a coherent table of n rows is H r for a subgroup H of order n: there are (number of subgroups of order n) * 24 / n
subgroups_by_order = {}
for size in (1, 2, 3, 4):
    subgroups_by_order[size] = sum(1 for H in combinations(arrs4, size)
                                   if ident(4) in H and is_subgroup(H))
assert subgroups_by_order == {1: 1, 2: 9, 3: 4, 4: 7}
assert all(count_coherent[s] == subgroups_by_order[s] * 24 // s for s in (1, 2, 3, 4))
done("grp.permutations.coherent-table-is-coset (all tables on 2 and 3 symbols; tables of at most 4 rows on 4 symbols)")


def word(s, alphabet="abcd"):
    return tuple(alphabet.index(ch) + 1 for ch in s)


def cyc_letters(text):
    t = text
    for i, ch in enumerate("abcd"):
        t = t.replace(ch, str(i + 1))
    return cyc(t, 4)


# --- grp.permutations.eg-cayley-tables-of-arrangements --------------------------------
X3 = "abc"
r = [tuple(X3.index(c) + 1 for c in w) for w in ("abc", "bca", "cab")]
A = transition_sets(r)
assert len(set(A)) == 1 and is_subgroup(A[0]) and A[0] == frozenset({cyc("e", 3), cyc("(1 2 3)", 3), cyc("(1 3 2)", 3)})
r2 = [tuple(X3.index(c) + 1 for c in w) for w in ("abc", "bca", "bac")]
A2 = transition_sets(r2)
assert A2[0] == frozenset({cyc("e", 3), cyc("(1 2 3)", 3), cyc("(1 2)", 3)}) and not is_subgroup(A2[0])
assert A2[1] == frozenset({cyc("e", 3), cyc("(1 3 2)", 3), cyc("(1 3)", 3)})
assert A2[2] == frozenset({cyc("e", 3), cyc("(1 2)", 3), cyc("(1 3)", 3)})
# the multiplication table of S_3, rows read as arrangements of S_3: coherent with group lambda(S_3)
els = S3[0]
rows = [tuple(els.index(compose(g, x)) + 1 for x in els) for g in els]
A3 = transition_sets(rows)
assert len(set(A3)) == 1 and A3[0] == frozenset(lam(S3, g) for g in els)
done("grp.permutations.eg-cayley-tables-of-arrangements")

# --- grp.permutations.eg-cayley-small-groups -----------------------------------------
assert [lam(GROUPS["C3"], g) for g in range(3)] == [cyc(c, 3) for c in ["e", "(1 2 3)", "(1 3 2)"]]
L3 = {lam(S3, g) for g in S3_LIST}
assert lam(S3, cyc("(1 2 3)", 3)) == cyc("(1 2 3)(4 5 6)", 6)
assert lam(S3, cyc("(1 2)", 3)) == cyc("(1 4)(2 6)(3 5)", 6)
assert lam(S3, cyc("(1 3 2)", 3)) == cyc("(1 3 2)(4 6 5)", 6)
assert lam(S3, cyc("(1 3)", 3)) == cyc("(1 5)(2 4)(3 6)", 6)
assert lam(S3, cyc("(2 3)", 3)) == cyc("(1 6)(2 5)(3 4)", 6)
assert sorted(sign(p) for p in L3) == [-1, -1, -1, 1, 1, 1]
assert compose(cyc("(1 2 3)", 3), cyc("(1 2)", 3)) == cyc("(1 3)", 3)
done("grp.permutations.eg-cayley-small-groups")

# --- grp.permutations.eg-cayley-quaternion --------------------------------------------
Q = GROUPS["Q8"]
qi, qj, qk, qm = (1, "i"), (1, "j"), (1, "k"), (-1, "1")
assert lam(Q, qi) == cyc("(1 2 5 6)(3 4 7 8)", 8)
assert lam(Q, qj) == cyc("(1 3 5 7)(2 8 6 4)", 8)
assert lam(Q, qk) == cyc("(1 4 5 8)(2 3 6 7)", 8)
assert lam(Q, qm) == cyc("(1 5)(2 6)(3 7)(4 8)", 8)
assert compose(lam(Q, qi), lam(Q, qj)) == lam(Q, qk)
assert compose(lam(Q, qi), lam(Q, qi)) == lam(Q, qm)
assert all(sign(lam(Q, g)) == 1 for g in Q[0])
done("grp.permutations.eg-cayley-quaternion")

# --- grp.permutations.eg-cayley-klein-four-in-s4 --------------------------------------
f = {(0, 0): cyc("e", 4), (1, 0): cyc("(1 2)(3 4)", 4), (0, 1): cyc("(1 3)(2 4)", 4), (1, 1): cyc("(1 4)(2 3)", 4)}
assert len(set(f.values())) == 4
assert all(compose(f[x], f[y]) == f[V4[1](x, y)] for x in V4[0] for y in V4[0])
assert compose(f[(1, 0)], f[(1, 1)]) == cyc("(1 3)(2 4)", 4) == f[(0, 1)]
assert all(f[x] == lam(V4, x) for x in V4[0])
done("grp.permutations.eg-cayley-klein-four-in-s4")

# --- grp.permutations.eg-cayley-numbers-and-matrices: nothing finite to check -----------

# --- grp.permutations.eg-cayley-search-in-symmetric-groups ----------------------------
A4set = set(A4[0])
assert len(A4set) == 12
subs6 = [S for S in combinations(sorted(A4set), 6) if ident(4) in S and is_subgroup(S)]
assert subs6 == []
done("grp.permutations.eg-cayley-search-in-symmetric-groups (A_4 has no subgroup of order 6)")

# --- grp.permutations.eg-cayley-minimal-degrees ---------------------------------------
D4sq = generate([cyc("(1 2 3 4)", 4), cyc("(2 4)", 4)], 4)
assert len(D4sq) == 8
QQ = generate([lam(Q, qi), lam(Q, qj)], 8)
assert len(QQ) == 8
# every non-trivial subgroup of Q_8 contains -1: every element other than 1 has a power equal to -1
assert all(g == (1, "1") or g == qm or Q[1](g, g) == qm for g in Q[0])
# Q_8 is not a subgroup of S_7 (search through pairs of elements of order 4 with equal square)
S7 = list(permutations(range(1, 8)))
ord4 = [p for p in S7 if order(p) == 4]
found = False
for x in ord4:
    x2 = compose(x, x)
    for y in ord4:
        if compose(y, y) == x2 and compose(prod(y, x, inverse(y)), x) == ident(7) and y not in (x, inverse(x)):
            found = True
            break
    if found:
        break
assert not found
done("grp.permutations.eg-cayley-minimal-degrees (D_4 in S_4; no copy of Q_8 in S_7)")

# --- grp.permutations.eg-cayley-conjugation-not-faithful ------------------------------


def conj_map(G, g):
    els, mul = G
    gi = inv_el(G, g)
    return tuple(els.index(mul(mul(g, x), gi)) + 1 for x in els)


for name in ("S3", "D4", "Q8", "V4", "C6", "A4"):
    G = GROUPS[name]
    els, mul = G
    kern = [g for g in els if conj_map(G, g) == ident(len(els))]
    assert sorted(map(str, kern)) == sorted(map(str, centre(G)))
    assert all(compose(conj_map(G, g), conj_map(G, h)) == conj_map(G, mul(g, h)) for g in els for h in els)
done("grp.permutations.eg-cayley-conjugation-not-faithful")

# --- grp.permutations.false-cayley-degree-is-least ------------------------------------
assert all((factorial(n - 1)) % n != 0 for n in (2, 3, 4, 5))
assert 6 in element_orders_of_sn(5) and 6 not in element_orders_of_sn(4)
assert order(cyc("(1 2)(3 4 5)", 5)) == 6
done("grp.permutations.false-cayley-degree-is-least")

# --- grp.permutations.false-right-multiplication-is-a-homomorphism ---------------------
g, h = cyc("(1 2)", 3), cyc("(1 3)", 3)
assert compose(right_plain(S3, g), right_plain(S3, h)) != right_plain(S3, compose(g, h))
assert compose(right_plain(S3, h), right_plain(S3, g)) == right_plain(S3, compose(g, h))
assert compose(g, h) == cyc("(1 3 2)", 3) and compose(h, g) == cyc("(1 2 3)", 3)
for name in ("C4", "V4", "C6", "C5"):
    G = GROUPS[name]
    assert all(compose(right_plain(G, a), right_plain(G, b)) == right_plain(G, G[1](a, b)) for a in G[0] for b in G[0])
done("grp.permutations.false-right-multiplication-is-a-homomorphism")

# --- grp.permutations.false-order-four-times-odd ---------------------------------------
assert sorted({order(p) for p in A4[0]}) == [1, 2, 3]
assert len(even_part(A4)) == 12
done("grp.permutations.false-order-four-times-odd")

# --- grp.permutations.false-regular-image-is-normal ------------------------------------


def is_normal_in_sym(H, n):
    H = set(H)
    return all(prod(s, x, inverse(s)) in H for s in permutations(range(1, n + 1)) for x in H)


C4img = {lam(C4, g) for g in C4[0]}
assert C4img == {cyc(c, 4) for c in ["e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)"]}
assert not is_normal_in_sym(C4img, 4)
assert prod(cyc("(1 2)", 4), cyc("(1 2 3 4)", 4), cyc("(1 2)", 4)) == cyc("(1 3 4 2)", 4)
for name in ("C1", "C2", "C3", "V4"):
    G = GROUPS[name]
    assert is_normal_in_sym({lam(G, g) for g in G[0]}, len(G[0]))
done("grp.permutations.false-regular-image-is-normal")

# --- grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate --------------------
a, b = cyc("(1 2)", 4), cyc("(1 2)(3 4)", 4)
assert all(prod(s, a, inverse(s)) != b for s in permutations(range(1, 5)))
done("grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate")

# --- exercises --------------------------------------------------------------------------
C6 = GROUPS["C6"]
assert [lam(C6, k) for k in range(6)] == [cyc(c, 6) for c in
        ["e", "(1 2 3 4 5 6)", "(1 3 5)(2 4 6)", "(1 4)(2 5)(3 6)", "(1 5 3)(2 6 4)", "(1 6 5 4 3 2)"]]
assert [sign(lam(C6, k)) for k in range(6)] == [1, -1, 1, -1, 1, -1]
done("x.grp.permutations.cayley.01")

D4 = GROUPS["D4"]
assert lam(D4, (1, 0)) == cyc("(1 2 3 4)(5 6 7 8)", 8)
assert lam(D4, (0, 1)) == cyc("(1 5)(2 8)(3 7)(4 6)", 8)
assert all(sign(lam(D4, g)) == 1 for g in D4[0])
done("x.grp.permutations.cayley.02")

for name, G in GROUPS.items():
    if len(G[0]) % 2 == 1:
        assert all(sign(lam(G, g)) == 1 for g in G[0])
assert sign(lam(GROUPS["C8"], 1)) == -1
done("x.grp.permutations.cayley.03")


def lambda_in_alternating(G):
    return all(sign(lam(G, g)) == 1 for g in G[0])


def has_full_two_element(G):
    a, _ = two_part(len(G[0]))
    return a >= 1 and any(el_order(G, g) == 2 ** a for g in G[0])


for name, G in GROUPS.items():
    assert lambda_in_alternating(G) == (not has_full_two_element(G)), name
assert lambda_in_alternating(GROUPS["A4"]) and lambda_in_alternating(GROUPS["Q8"]) and lambda_in_alternating(GROUPS["D4"])
assert not lambda_in_alternating(GROUPS["S3"]) and not lambda_in_alternating(GROUPS["C8"])
assert not lambda_in_alternating(GROUPS["Dic3"]) and lambda_in_alternating(GROUPS["C2xC6"])
S4G = S4
assert max(order(p) for p in S4G[0]) == 4
assert sorted({order(p) for p in S4G[0]}) == [1, 2, 3, 4]
assert lambda_in_alternating(S4G) and not has_full_two_element(S4G)
assert lambda_in_alternating(GROUPS["V4"]) and not lambda_in_alternating(GROUPS["C2"])
assert not lambda_in_alternating(GROUPS["C4"])
done("x.grp.permutations.cayley.04")

assert sorted(even_part(C6)) == [0, 2, 4]
assert sorted(even_part(S3)) == sorted([cyc("e", 3), cyc("(1 2 3)", 3), cyc("(1 3 2)", 3)])
for n in (5, 7):
    assert sorted(even_part(GROUPS[f"D{n}"])) == [(k, 0) for k in range(n)]
done("x.grp.permutations.cayley.05")

for name in ("C6", "S3", "D5", "D7", "C10"):
    G = GROUPS[name]
    K = even_part(G)
    assert 1 < len(K) < len(G[0]) and is_normal_subgroup(G, K)
done("x.grp.permutations.cayley.06")

for name in ("C6", "S3", "D5", "C10", "D7"):
    G = GROUPS[name]
    for g in G[0]:
        if el_order(G, g) == 2:
            assert cycle_type(lam(G, g)) == [2] * (len(G[0]) // 2) and sign(lam(G, g)) == -1
done("x.grp.permutations.cayley.07")

# exercise 8: in S_3 the map x -> x g reverses products, checked above under the false statement
done("x.grp.permutations.cayley.08 (the witness in S_3, see the false statement)")

# exercise 10: minimal degrees
assert 4 in element_orders_of_sn(4) and 4 not in element_orders_of_sn(3)
assert factorial(3) % 4 != 0 and factorial(3) % 8 != 0
assert 6 in element_orders_of_sn(5) and 6 not in element_orders_of_sn(4)
E3 = generate([cyc("(1 2)", 6), cyc("(3 4)", 6), cyc("(5 6)", 6)], 6)
assert len(E3) == 8 and all(compose(x, x) == ident(6) for x in E3)
S5 = list(permutations(range(1, 6)))
invs5 = [p for p in S5 if order(p) == 2]
assert len(invs5) == 25
elem8 = False
for x, y, z in combinations(invs5, 3):
    if compose(x, y) == compose(y, x) and compose(x, z) == compose(z, x) and compose(y, z) == compose(z, y):
        if len(generate([x, y, z], 5)) == 8:
            elem8 = True
assert not elem8
done("x.grp.permutations.cayley.10")

for name in ("S3", "D4", "Q8", "C6", "V4", "A4"):
    G = GROUPS[name]
    Ls = {lam(G, g) for g in G[0]}
    Rs = {rho(G, g) for g in G[0]}
    assert Ls & Rs == {lam(G, z) for z in centre(G)}
    abelian = len(centre(G)) == len(G[0])
    assert (Ls == Rs) == abelian
done("x.grp.permutations.cayley.11")

# exercise 12: alpha lambda(g) alpha^-1 = lambda(alpha(g)); the normaliser of lambda(S_3) in S_6 has order 36
Ls3 = {lam(S3, g) for g in S3_LIST}
N = [p for p in permutations(range(1, 7)) if {prod(p, x, inverse(p)) for x in Ls3} == Ls3]
assert len(N) == 36
for s in S3_LIST:                      # inner automorphisms of S_3, as permutations of S_3
    alpha = {x: prod(s, x, inverse(s)) for x in S3_LIST}
    alpha_perm = tuple(S3_LIST.index(alpha[x]) + 1 for x in S3_LIST)
    for g in S3_LIST:
        assert prod(alpha_perm, lam(S3, g), inverse(alpha_perm)) == lam(S3, alpha[g])
    assert alpha_perm in N
done("x.grp.permutations.cayley.12")

for name, size in (("S3", 6), ("D4", 4), ("Q8", 4), ("V4", 1), ("C6", 1)):
    G = GROUPS[name]
    assert len({conj_map(G, g) for g in G[0]}) == size
    assert len(G[0]) // len(centre(G)) == size
done("x.grp.permutations.cayley.13")

T1 = [word(w) for w in ("abcd", "badc", "cdab", "dcba")]
T2 = [word(w) for w in ("abcd", "bacd", "cdab", "dcba")]
A_T1 = transition_sets(T1)
assert len(set(A_T1)) == 1
assert A_T1[0] == frozenset(cyc_letters(c) for c in ["e", "(a b)(c d)", "(a c)(b d)", "(a d)(b c)"])
A_T2 = transition_sets(T2)
assert A_T2[0] == frozenset(cyc_letters(c) for c in ["e", "(a b)", "(a c)(b d)", "(a d)(b c)"])
assert A_T2[1] == frozenset(cyc_letters(c) for c in ["e", "(a b)", "(a d b c)", "(a c b d)"])
assert not is_subgroup(A_T2[0])
assert compose(cyc_letters("(a b)"), cyc_letters("(a c)(b d)")) == cyc_letters("(a c b d)")
done("x.grp.permutations.cayley.14")


def latin_rows(n):
    """All Latin squares of order n with first row 1..n, as lists of rows."""
    out = []

    def ext(rows):
        if len(rows) == n:
            out.append(list(rows))
            return
        for p in permutations(range(1, n + 1)):
            if all(p[c] != r[c] for r in rows for c in range(n)):
                ext(rows + [p])
    ext([ident(n)])
    return out


L4 = latin_rows(4)
assert len(L4) == 24
assert all(len(set(transition_sets(rows))) == 1 for rows in L4)
fpf4 = [p for p in permutations(range(1, 5)) if all(p[i] != i + 1 for i in range(4))]
assert len(fpf4) == 9 and sum(1 for p in fpf4 if cycle_type(p) == [4]) == 6
W = [(1, 2, 3, 4, 5), (2, 1, 4, 5, 3), (3, 4, 5, 1, 2), (4, 5, 2, 3, 1), (5, 3, 1, 2, 4)]
assert all(sorted(r[c] for r in W) == [1, 2, 3, 4, 5] for c in range(5))
assert all(sorted(r) == [1, 2, 3, 4, 5] for r in W)
assert compose(W[1], inverse(W[0])) == cyc("(1 2)(3 4 5)", 5) and order(cyc("(1 2)(3 4 5)", 5)) == 6
assert len(set(transition_sets(W))) > 1
done("x.grp.permutations.cayley.15")

t7, u7 = cyc("(1 2 3 4 5 6 7)", 7), cyc("(2 3 5)(4 7 6)", 7)
# point x + 1 stands for the residue x mod 7: t is x -> x + 1 and u is x -> 2x
assert all(t7[x] == (x + 1) % 7 + 1 for x in range(7)) and all(u7[x] == (2 * x) % 7 + 1 for x in range(7))
assert prod(u7, t7, inverse(u7)) == compose(t7, t7)
G21 = generate([t7, u7], 7)
assert len(G21) == 21 and compose(t7, u7) != compose(u7, t7)
done("x.grp.permutations.cayley.16")

klein_subs = [H for H in combinations(sorted(permutations(range(1, 5))), 4)
              if ident(4) in H and is_subgroup(H) and all(compose(x, x) == ident(4) for x in H)]
assert len(klein_subs) == 4
regular = [H for H in klein_subs if all(all(x[i] != i + 1 for i in range(4)) for x in H if x != ident(4))]
assert regular == [tuple(sorted(f.values()))]
# every labelling of V_4 gives the same image
imgs = set()
for order_ in permutations(V4[0]):
    imgs.add(frozenset(lam((list(order_), V4[1]), g) for g in V4[0]))
assert imgs == {frozenset(f.values())}
done("x.grp.permutations.cayley.17")

S5gen = generate([cyc("(1 2)", 5), cyc("(1 2 3 4 5)", 5)], 5)
assert len(S5gen) == 120
E = GROUPS["C2^3"]
# in C_2^3 every element is its own inverse and the group is abelian, so x and y generate {e, x, y, xy}
assert all(E[1](x, x) == identity_el(E) for x in E[0])
assert max(len({identity_el(E), x, y, E[1](x, y)}) for x in E[0] for y in E[0]) == 4
done("x.grp.permutations.cayley.18")

stab456 = {p + (4, 5, 6) for p in permutations(range(1, 4))}
assert all(cycle_type(lam(S3, cyc("(1 2)", 3))) != cycle_type(x) for x in stab456 if order(x) == 2)
assert cycle_type(cyc("(1 2)", 6)) == [2, 1, 1, 1, 1]
els = S3_LIST
iota = tuple(els.index(inv_el(S3, x)) + 1 for x in els)
assert {prod(iota, lam(S3, g), iota) for g in els} == {rho(S3, g) for g in els}
assert iota == cyc("(2 3)", 6)
done("x.grp.permutations.cayley.19")

for name in ("C8", "Dic3", "C12", "C4", "S3", "D5", "C2xC6"):
    G = GROUPS[name]
    n = len(G[0])
    a, m = two_part(n)
    if not has_full_two_element(G):
        continue
    odd_subs = [S for S in combinations(G[0], m) if identity_el(G) in S and is_normal_subgroup(G, S)]
    all_subs = [S for S in combinations(G[0], m)
                if identity_el(G) in S and all(G[1](x, y) in S for x in S for y in S)]
    assert len(odd_subs) == 1 and len(all_subs) == 1, name
A4n3 = [S for S in combinations(A4[0], 3) if ident(4) in S and is_normal_subgroup(A4, S)]
assert A4n3 == [] and not has_full_two_element(A4)
done("x.grp.permutations.cayley.20 (C_8, the dicyclic group of order 12, C_12, C_4, S_3, D_5)")

assert comb(factorial(3), 3) == 20 and 3 ** 9 == 19683
done("x.grp.permutations.cayley.21 (the two bounds for n = 3)")
