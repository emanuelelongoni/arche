"""Checks of the concrete claims in 04-dihedral-groups.md.

Run from the cluster directory: python3 checks/dihedral.py

Conventions. A permutation of {0, ..., m-1} is a tuple p with p[i] the image of i.
mul(p, q) is the lesson's product pq: apply q first, then p (right to left). sympy's
Permutation multiplies the other way round, so it is not used for products here; sympy
is used only for the coset enumeration of the three presentations.
D_n has order 2n. Labels are 0..n-1 unless a comment says the lesson numbers from 1.
"""
from itertools import permutations, product
from math import cos, factorial, gcd, lcm, pi, sin


def done(unit):
    print("ok", unit)


# --- permutations -------------------------------------------------------------------
def mul(p, q):
    return tuple(p[i] for i in q)


def ident(m):
    return tuple(range(m))


def inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def power(p, k):
    out = ident(len(p))
    base = p if k >= 0 else inv(p)
    for _ in range(abs(k)):
        out = mul(out, base)
    return out


def order(p):
    e, q, k = ident(len(p)), p, 1
    while q != e:
        q, k = mul(q, p), k + 1
    return k


def generate(gens, m):
    e = ident(m)
    seen, frontier = {e}, [e]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = mul(h, g)
                if x not in seen:
                    seen.add(x)
                    new.append(x)
        frontier = new
    return seen


def cyc(cycles, m, base=0):
    """The permutation with the given disjoint cycles; `base` is the smallest label."""
    p = list(range(m))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - base] = c[(i + 1) % len(c)] - base
    return tuple(p)


def sign(p):
    seen, s = set(), 1
    for i in range(len(p)):
        if i not in seen:
            length, j = 0, i
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            if length % 2 == 0:
                s = -s
    return s


def aff(n, eps, b):
    """x -> eps*x + b on Z/n."""
    return tuple((eps * x + b) % n for x in range(n))


def rot(n, k=1):          # rho^k : x -> x + k
    return aff(n, 1, k)


def refl(n, k=0):         # sigma rho^k : x -> -x - k
    return aff(n, -1, -k)


def dn(n):
    return [rot(n, k) for k in range(n)] + [refl(n, k) for k in range(n)]


def phi(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)


# --- the abstract model (a, k) = sigma^a rho^k, valid for every n >= 1 ----------------
def pm(n):
    def m(x, y):
        (a, k), (b, l) = x, y
        return ((a + b) % 2, ((-1) ** b * k + l) % n)
    return m


def p_elements(n):
    return [(a, k) for a in (0, 1) for k in range(n)]


def p_order(n, x):
    m, e, q, k = pm(n), (0, 0), x, 1
    while q != e:
        q, k = m(q, x), k + 1
    return k


def p_generate(n, gens):
    m, e = pm(n), (0, 0)
    seen, frontier = {e}, [e]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = m(h, g)
                if x not in seen:
                    seen.add(x)
                    new.append(x)
        frontier = new
    return seen


# --- 2x2 matrices with exact entries ----------------------------------------------------
def mmul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


I2 = ((1, 0), (0, 1))
S = ((-1, 0), (0, 1))


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


# --- grp.zoo.pair-pentagon-and-hexagon ------------------------------------------------
pent = {0: ([(1, 4), (2, 3)], 0), 1: ([(0, 2), (3, 4)], 2), 2: ([(1, 3), (0, 4)], 4),
        3: ([(2, 4), (0, 1)], 1), 4: ([(0, 3), (1, 2)], 3)}
for vertex, (cycles, c) in pent.items():
    p = cyc(cycles, 5)
    assert p == aff(5, -1, c) and [x for x in range(5) if p[x] == x] == [vertex]
hexa = [([(1, 5), (2, 4)], 0, [0, 3]), ([(0, 2), (3, 5)], 2, [1, 4]), ([(0, 4), (1, 3)], 4, [2, 5]),
        ([(0, 1), (2, 5), (3, 4)], 1, []), ([(0, 3), (1, 2), (4, 5)], 3, []), ([(0, 5), (1, 4), (2, 3)], 5, [])]
for cycles, c, fixed in hexa:
    p = cyc(cycles, 6)
    assert p == aff(6, -1, c) and [x for x in range(6) if p[x] == x] == fixed
# edges through whose midpoints the last three axes pass
assert aff(6, -1, 1)[0] == 1 and aff(6, -1, 1)[3] == 4
assert aff(6, -1, 3)[1] == 2 and aff(6, -1, 3)[4] == 5
assert aff(6, -1, 5)[2] == 3 and aff(6, -1, 5)[5] == 0
for n in (5, 6):
    assert len(set(dn(n))) == 2 * n
    assert {aff(n, -1, c) for c in range(n)} == {refl(n, k) for k in range(n)}
    for c in range(n):
        for c2 in range(n):
            assert mul(aff(n, -1, c), aff(n, -1, c2)) == rot(n, c - c2)
        assert mul(aff(n, -1, c), mul(rot(n), aff(n, -1, c))) == rot(n, -1)
        # x fixed iff 2x = c
        assert [x for x in range(n) if aff(n, -1, c)[x] == x] == [x for x in range(n) if (2 * x - c) % n == 0]
# the axis of x -> c - x passes through the centre and the point at clockwise angle pi c / n
for n in (5, 6):
    V = [(sin(2 * pi * k / n), cos(2 * pi * k / n)) for k in range(n)]
    for c in range(n):
        ax = (sin(pi * c / n), cos(pi * c / n))
        for x in range(n):
            dot = V[x][0] * ax[0] + V[x][1] * ax[1]
            img = (2 * dot * ax[0] - V[x][0], 2 * dot * ax[1] - V[x][1])   # reflection in the line R ax
            y = (c - x) % n
            assert abs(img[0] - V[y][0]) < 1e-9 and abs(img[1] - V[y][1]) < 1e-9
        for c2 in range(n):   # composite of the reflections in axes at angles pi c / n, pi c' / n turns v_x to v_{x + c - c'}
            ax2 = (sin(pi * c2 / n), cos(pi * c2 / n))
            for x in range(n):
                d1 = V[x][0] * ax2[0] + V[x][1] * ax2[1]
                p1 = (2 * d1 * ax2[0] - V[x][0], 2 * d1 * ax2[1] - V[x][1])
                d2 = p1[0] * ax[0] + p1[1] * ax[1]
                p2 = (2 * d2 * ax[0] - p1[0], 2 * d2 * ax[1] - p1[1])
                y = (x + c - c2) % n
                assert abs(p2[0] - V[y][0]) < 1e-9 and abs(p2[1] - V[y][1]) < 1e-9
done("grp.zoo.pair-pentagon-and-hexagon")

# --- grp.zoo.dn-order, grp.zoo.dn-vertex-labelling (instances, n = 3..12) -------------
for n in range(3, 13):
    V = [(sin(2 * pi * k / n), cos(2 * pi * k / n)) for k in range(n)]
    delta = 2 * sin(pi / n)
    for j in range(n):
        for k in range(n):
            d = ((V[j][0] - V[k][0]) ** 2 + (V[j][1] - V[k][1]) ** 2) ** 0.5
            m = (j - k) % n
            assert abs(d - 2 * sin(pi * m / n)) < 1e-9
            assert (abs(d - delta) < 1e-9) == (m in (1, n - 1))
    c, s = cos(2 * pi / n), sin(2 * pi / n)
    for x in range(n):
        a, b = V[x]
        ra, rb = c * a + s * b, -s * a + c * b            # R v_x
        assert abs(ra - V[(x + 1) % n][0]) < 1e-9 and abs(rb - V[(x + 1) % n][1]) < 1e-9
        assert abs(-a - V[(-x) % n][0]) < 1e-9 and abs(b - V[(-x) % n][1]) < 1e-9   # S v_x
    D = dn(n)
    assert len(set(D)) == 2 * n
    for p in D:        # each preserves adjacency
        assert all((p[(x + 1) % n] - p[x]) % n in (1, n - 1) for x in range(n))
    # exactly one element for each image k of 0 and each sign
    assert len({(p[0], (p[1] - p[0]) % n) for p in D}) == 2 * n
    if n <= 8:         # exhaustive: adjacency-preserving permutations are exactly these
        adj = [p for p in permutations(range(n)) if all((p[(x + 1) % n] - p[x]) % n in (1, n - 1) for x in range(n))]
        assert set(adj) == set(D)
    # stabiliser of vertex 0 and orbit
    assert [p for p in D if p[0] == 0] == [rot(n, 0), refl(n, 0)] and {p[0] for p in D} == set(range(n))
    # cycle forms with vertices numbered 1..n
    rho1 = cyc([tuple(range(1, n + 1))], n, base=1)
    assert rho1 == rot(n)
    last = n // 2 if n % 2 == 0 else (n + 1) // 2
    transp = [(j, n + 2 - j) for j in range(2, last + 1)]
    assert transp[-1] == ((n // 2, n // 2 + 2) if n % 2 == 0 else ((n + 1) // 2, (n + 3) // 2))
    assert cyc(transp, n, base=1) == refl(n)
    assert len(transp) == (n // 2 - 1 if n % 2 == 0 else (n - 1) // 2)
    assert transp == [(j, n + 2 - j) for j in range(2, n + 1) if 2 * j < n + 2]   # 2 <= j < n/2 + 1
    small = {3: [(2, 3)], 4: [(2, 4)], 5: [(2, 5), (3, 4)], 6: [(2, 6), (3, 5)]}
    if n in small:
        assert transp == small[n] and cyc(small[n], n, base=1) == refl(n)
    fixed = [x + 1 for x in range(n) if refl(n)[x] == x]
    assert fixed == ([1, n // 2 + 1] if n % 2 == 0 else [1])
    # homomorphism property of the labelling formulas
    for k in range(n):
        assert power(rot(n), k) == aff(n, 1, k) and mul(refl(n), power(rot(n), k)) == aff(n, -1, -k)
done("grp.zoo.dn-order (instances n = 3..12; exhaustive for n <= 8)")
done("grp.zoo.dn-vertex-labelling (instances n = 3..12)")

# --- grp.zoo.dn-normal-form (instances) ---------------------------------------------------
for n in range(3, 13):
    r, sg, e = rot(n), refl(n), ident(n)
    assert order(r) == n and order(sg) == 2 and mul(sg, mul(r, sg)) == inv(r)
    assert sg not in {power(r, k) for k in range(n)}

    def el(a, k):
        return mul(power(sg, a % 2), power(r, k % n))

    assert len({el(a, k) for a in (0, 1) for k in range(n)}) == 2 * n
    for a, b in product((0, 1), repeat=2):
        for k, l in product(range(n), repeat=2):
            assert mul(el(a, k), el(b, l)) == el(a + b, (-1) ** b * k + l)
    for k in range(n):
        assert mul(power(r, k), sg) == el(1, -k) and order(el(1, k)) == 2
        for l in range(n):
            assert mul(el(1, k), el(1, l)) == el(0, l - k)
    # the abstract model has the same table
    m = pm(n)
    for x in p_elements(n):
        for y in p_elements(n):
            assert mul(el(*x), el(*y)) == el(*m(x, y))
for n in range(1, 9):   # the abstract model is a group for n >= 1
    m, E = pm(n), p_elements(n)
    assert all(m(m(x, y), z) == m(x, m(y, z)) for x in E for y in E for z in E)
    assert all(m((0, 0), x) == x == m(x, (0, 0)) for x in E)
# the matrix model for the exactly representable n = 1, 2, 4
for n, R in ((1, I2), (2, ((-1, 0), (0, -1))), (4, ((0, 1), (-1, 0)))):
    pw = [I2]
    for _ in range(n - 1):
        pw.append(mmul(pw[-1], R))
    assert mmul(pw[-1], R) == I2 and all(x != I2 for x in pw[1:]) and len(set(pw)) == n
    Rinv = pw[-1] if n > 1 else I2
    assert mmul(S, S) == I2 and S != I2 and mmul(S, mmul(R, S)) == Rinv
    M = pw + [mmul(S, x) for x in pw]
    assert len(set(M)) == 2 * n and all(mmul(x, y) in M for x in M for y in M)
    assert all(det(x) == 1 for x in pw) and all(det(mmul(S, x)) == -1 for x in pw)
    if n == 1:
        assert set(M) == {I2, S}
    if n == 2:
        assert set(M) == {I2, R, S, mmul(S, R)} and all(mmul(x, x) == I2 for x in M)
        assert all(mmul(x, y) == mmul(y, x) for x in M for y in M)
    assert all(x[0][1] == x[1][0] for x in M[n:])               # S R^k symmetric (exact)
# part 5 in floating point, n = 1..12: S R^k is the displayed symmetric matrix of determinant -1,
# the reflection in the line through 0 and u_k; u_k points at the fixed vertex or exchanged edge midpoint
def fclose(A, B):
    return all(abs(A[i][j] - B[i][j]) < 1e-9 for i in range(2) for j in range(2))


def fapply(A, v):
    return (A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1])


for n in range(1, 13):
    c, s_ = cos(2 * pi / n), sin(2 * pi / n)
    Rf = ((c, s_), (-s_, c))
    Rk = I2
    for k in range(n):
        th = 2 * pi * k / n
        assert fclose(Rk, ((cos(th), sin(th)), (-sin(th), cos(th))))
        M_ = mmul(S, Rk)
        assert fclose(M_, ((-cos(th), -sin(th)), (-sin(th), cos(th))))
        assert abs(M_[0][1] - M_[1][0]) < 1e-12 and abs(det(M_) + 1) < 1e-9 and abs(det(Rk) - 1) < 1e-9
        u, w = (-sin(th / 2), cos(th / 2)), (cos(th / 2), sin(th / 2))
        Mu, Mw = fapply(M_, u), fapply(M_, w)
        assert abs(Mu[0] - u[0]) < 1e-9 and abs(Mu[1] - u[1]) < 1e-9
        assert abs(Mw[0] + w[0]) < 1e-9 and abs(Mw[1] + w[1]) < 1e-9
        if n >= 3:
            V = [(sin(2 * pi * j / n), cos(2 * pi * j / n)) for j in range(n)]
            pts = [V[x] for x in range(n) if (2 * x + k) % n == 0]
            pts += [((V[x][0] + V[(x + 1) % n][0]) / 2, (V[x][1] + V[(x + 1) % n][1]) / 2)
                    for x in range(n) if (2 * x + k + 1) % n == 0]
            assert pts and all(abs(u[0] * q[1] - u[1] * q[0]) < 1e-9 for q in pts)   # on the axis
        Rk = mmul(Rk, Rf)
    for i in range(n):   # axes of sigma rho^i, sigma rho^j meet at pi (j - i)/n; product turns through 2 pi (j - i)/n
        for j in range(n):
            ui, uj = (-sin(pi * i / n), cos(pi * i / n)), (-sin(pi * j / n), cos(pi * j / n))
            cosang = ui[0] * uj[0] + ui[1] * uj[1]
            assert abs(abs(cosang) - abs(cos(pi * (j - i) / n))) < 1e-9
done("grp.zoo.dn-normal-form (instances n = 3..12; matrices exact for n = 1, 2, 4 and in floating point for n = 1..12)")
done("grp.zoo.eg-d1-and-d2 (the matrix groups only)")
assert len({aff(2, e_, b) for e_ in (1, -1) for b in range(2)}) == 2
assert len({aff(1, e_, b) for e_ in (1, -1) for b in range(1)}) == 1

# --- grp.zoo.dn-presentation-rotation-reflection (instances inside S_5) --------------------
S5 = list(permutations(range(5)))
E5 = ident(5)
ORD5 = {p: order(p) for p in S5}
count_pairs = 0
for n in range(1, 9):
    cand_r = [p for p in S5 if n % ORD5[p] == 0]
    cand_s = [p for p in S5 if ORD5[p] <= 2]
    for r in cand_r:
        rinv = inv(r)
        cyc_r = {power(r, k) for k in range(ORD5[r])}
        for s in cand_s:
            if mul(s, mul(r, s)) != rinv:
                continue
            count_pairs += 1
            G = generate([r, s], 5)
            assert (2 * n) % len(G) == 0                                   # part 2
            nf = {mul(power(s, a), power(r, k)) for a in (0, 1) for k in range(n)}
            assert nf == G                                                 # part 1
            iii = ORD5[r] == n and s not in cyc_r
            assert (len(G) == 2 * n) == iii                                # part 3
            if n >= 3 and ORD5[r] == n:
                assert iii and s != E5                                     # part 4 (s != e follows)
            # the map sigma^a rho^k -> s^a r^k respects the multiplication rule
            for a, b in product((0, 1), repeat=2):
                for k, l in product(range(n), repeat=2):
                    lhs = mul(mul(power(s, a), power(r, k)), mul(power(s, b), power(r, l)))
                    assert lhs == mul(power(s, (a + b) % 2), power(r, ((-1) ** b * k + l) % n))
assert count_pairs > 500
# part 4 fails for n = 1: the trivial group, r = s = e, r of order exactly 1, s in <r>, |G| = 1 != 2
e1_ = ident(1)
assert order(e1_) == 1 and e1_ in {power(e1_, k) for k in range(1)} and len(generate([e1_, e1_], 1)) == 1 != 2 * 1
done("grp.zoo.dn-presentation-rotation-reflection (parts 1-4, all pairs in S_5, n = 1..8; part 4 fails at n = 1)")

from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup

F, a_, b_ = free_group("a, b")
for n in range(1, 9):
    assert FpGroup(F, [a_ ** n, b_ ** 2, b_ * a_ * b_ * a_]).order() == 2 * n       # part 5
    assert FpGroup(F, [a_ ** 2, b_ ** n, (a_ * b_) ** 2]).order() == 2 * n          # w, z
    assert FpGroup(F, [a_ ** 2, b_ ** 2, (a_ * b_) ** n]).order() == 2 * n          # x, y
done("grp.zoo.dn-presentation-rotation-reflection part 5 and grp.zoo.dn-presentation-w-z (coset enumeration, n = 1..8)")

# --- grp.zoo.dn-two-involutions, grp.zoo.dn-presentation-w-z, exercise 16 ------------------
for m_ in (5, 6):
    Sm = list(permutations(range(m_)))
    invs = [p for p in Sm if order(p) == 2]
    assert len(invs) == (25 if m_ == 5 else 75)
    for x in invs:
        for y in invs:
            r = mul(x, y)
            n = order(r)
            G = generate([x, y], m_)
            assert len(G) == 2 * n
            assert x not in {power(r, k) for k in range(n)}
            assert mul(x, mul(r, x)) == inv(r) and (x == y) == (n == 1)
            if m_ == 5:     # exercise 16
                if n % 2 == 1:
                    g = power(r, (n - 1) // 2)
                    assert mul(g, mul(x, inv(g))) == y
                else:
                    z = power(r, n // 2)
                    assert order(z) == 2 and z not in (x, y) and mul(x, z) == mul(z, x) and mul(y, z) == mul(z, y)
done("grp.zoo.dn-two-involutions (all pairs of involutions in S_5 and S_6)")
for w in S5:
    if ORD5[w] <= 2:
        for z in S5:
            wz = mul(w, z)
            assert (mul(wz, wz) == E5) == (mul(w, mul(z, w)) == inv(z))
for n in range(1, 13):
    m = pm(n)
    sgm, rho = (1, 0), (0, 1 % n)
    x, y = sgm, m(sgm, rho)
    assert m(x, y) == rho and m(x, x) == (0, 0) == m(y, y) and p_order(n, m(x, y)) == n
    assert p_generate(n, [x, y]) == set(p_elements(n))
done("grp.zoo.dn-presentation-w-z (the equivalence for involutions of S_5; substitutions, n = 1..12)")

# --- grp.zoo.dn-minimal-generating-sets -------------------------------------------------
for n in range(1, 13):
    E = p_elements(n)
    orders = [p_order(n, x) for x in E]
    assert (max(orders) == 2 * n) == (n == 1)
    assert p_generate(n, [(0, 1 % n), (1, 0)]) == set(E)
    for i in range(n):
        for j in range(n):
            d = gcd(j - i, n)
            H = p_generate(n, [(1, i), (1, j)])
            assert len(H) == 2 * n // d
            assert sorted(p_order(n, h) for h in H) == sorted(p_order(n // d, h) for h in p_elements(n // d))
done("grp.zoo.dn-minimal-generating-sets (n = 1..12)")

# --- grp.zoo.dn-axis-convention -----------------------------------------------------------
for n in range(3, 13):
    r = rot(n)
    kinds = {"vertex": 0, "edge": 0}
    for k in range(n):
        t = refl(n, k)
        fixed = [x for x in range(n) if t[x] == x]
        edges = [x for x in range(n) if t[x] == (x + 1) % n and t[(x + 1) % n] == x]
        if n % 2 == 1:
            assert len(fixed) == 1 and len(edges) == 1
            x0 = fixed[0]                                       # the exchanged edge is opposite x0
            assert (2 * (x0 + (n - 1) // 2) + k + 1) % n == 0 and edges[0] == (x0 + (n - 1) // 2) % n
            assert (x0 + (n + 1) // 2) % n == (x0 - (n - 1) // 2) % n
        elif k % 2 == 0:
            assert len(fixed) == 2 and (fixed[1] - fixed[0]) == n // 2 and edges == []
            kinds["vertex"] += 1
        else:
            assert fixed == [] and len(edges) == 2 and (edges[1] - edges[0]) == n // 2
            kinds["edge"] += 1
        assert order(t) == 2 and mul(t, mul(r, t)) == inv(r)
        assert generate([r, t], n) == set(dn(n))
        phi_map = {}
        for j in range(n):
            phi_map[power(r, j)] = power(r, j)
            phi_map[mul(refl(n), power(r, j))] = mul(t, power(r, j))
        assert len(set(phi_map.values())) == 2 * n
        assert all(phi_map[mul(g, h)] == mul(phi_map[g], phi_map[h]) for g in phi_map for h in phi_map)
    if n % 2 == 0:
        assert kinds == {"vertex": n // 2, "edge": n // 2}
    # the half step theta conjugates sigma to sigma rho (floating point matrices)
    th = pi / n
    T = ((cos(th), sin(th)), (-sin(th), cos(th)))
    Tinv = ((cos(th), -sin(th)), (sin(th), cos(th)))
    R = ((cos(2 * th), sin(2 * th)), (-sin(2 * th), cos(2 * th)))
    lhs, rhs = mmul(Tinv, mmul(S, T)), mmul(S, R)
    assert all(abs(lhs[i][j] - rhs[i][j]) < 1e-9 for i in range(2) for j in range(2))
    assert fclose(mmul(T, T), R) and fclose(mmul(S, mmul(T, S)), Tinv)
    Rinv = ((cos(2 * th), -sin(2 * th)), (sin(2 * th), cos(2 * th)))
    assert fclose(mmul(T, mmul(S, Tinv)), mmul(S, Rinv))      # conjugation by theta gives sigma rho^-1
done("grp.zoo.dn-axis-convention (n = 3..12)")

# --- examples ----------------------------------------------------------------------------
rho5, sig5 = cyc([(1, 2, 3, 4, 5)], 5, 1), cyc([(2, 5), (3, 4)], 5, 1)
assert rho5 == rot(5) and sig5 == refl(5)
listed = [ident(5), rho5, cyc([(1, 3, 5, 2, 4)], 5, 1), cyc([(1, 4, 2, 5, 3)], 5, 1), cyc([(1, 5, 4, 3, 2)], 5, 1),
          sig5, cyc([(1, 5), (2, 4)], 5, 1), cyc([(1, 4), (2, 3)], 5, 1), cyc([(1, 3), (4, 5)], 5, 1),
          cyc([(1, 2), (3, 5)], 5, 1)]
assert listed == [power(rho5, k) for k in range(5)] + [mul(sig5, power(rho5, k)) for k in range(5)]
assert [[x + 1 for x in range(5) if p[x] == x] for p in listed[5:]] == [[1], [3], [5], [2], [4]]
assert mul(sig5, rho5)[0] == 4 and mul(sig5, mul(rho5, sig5)) == power(rho5, 4) == cyc([(1, 5, 4, 3, 2)], 5, 1)
assert len(generate([rho5, sig5], 5)) == 10 and factorial(5) == 120
done("grp.zoo.eg-pentagon-as-permutations")

assert set(dn(3)) == set(permutations(range(3)))
assert rot(3) == cyc([(1, 2, 3)], 3, 1) and refl(3) == cyc([(2, 3)], 3, 1)
assert all(2 * n < factorial(n) for n in range(4, 13)) and 2 * 3 == factorial(3)
done("grp.zoo.eg-triangle-is-s3")

n = 6
for j, size in ((1, 12), (2, 6), (3, 4)):
    assert len(generate([refl(6, 0), refl(6, j)], 6)) == size == 12 // gcd(j, 6)
assert generate([refl(6, 0), refl(6, 2)], 6) == {rot(6, 0), rot(6, 2), rot(6, 4), refl(6, 0), refl(6, 2), refl(6, 4)}
assert generate([refl(6, 0), refl(6, 3)], 6) == {rot(6, 0), rot(6, 3), refl(6, 0), refl(6, 3)}
pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
gen_pairs = [(i, j) for i, j in pairs if len(generate([refl(6, i), refl(6, j)], 6)) == 12]
assert len(pairs) == 15 and len(gen_pairs) == 6 and all((j - i) % 6 in (1, 5) for i, j in gen_pairs)
u6 = [(-sin(pi * k / 6), cos(pi * k / 6)) for k in range(6)]   # axis directions u_k of sigma rho^k, n = 6
assert abs(u6[0][0] * u6[1][0] + u6[0][1] * u6[1][1] - cos(pi / 6)) < 1e-12        # 30 degrees apart
assert abs(u6[0][0] * u6[3][0] + u6[0][1] * u6[3][1]) < 1e-12                       # perpendicular
assert order(rot(6, 3)) == 2
done("grp.zoo.eg-hexagon-two-reflections")

# --- false statements ---------------------------------------------------------------------
e1, t2 = ident(1), (1, 0)
for n in range(1, 9):                                   # (a) trivial group, (b) C_2 with r = e
    assert power(e1, n) == e1 and mul(e1, mul(e1, e1)) == e1 and len(generate([e1, e1], 1)) == 1 != 2 * n
    r, s = ident(2), t2
    assert power(r, n) == r and mul(s, s) == ident(2) and mul(s, mul(r, s)) == inv(r)
    assert len(generate([r, s], 2)) == 2 and (2 == 2 * n) == (n == 1)
r, s = rot(3), refl(3)                                  # (c) D_3 for n = 6
assert power(r, 6) == ident(3) and mul(s, s) == ident(3) and mul(s, mul(r, s)) == inv(r)
assert len(generate([r, s], 3)) == 6 != 12 and s not in {power(r, k) for k in range(3)}   # also exercise 8
assert order(e1) == 1 and e1 in {power(e1, k) for k in range(1)}   # (a) at n = 1: r of order exactly n, s in <r>
r = s = t2                                              # (d) n = 2 with exact orders
assert order(r) == 2 and order(s) == 2 and mul(s, mul(r, s)) == inv(r) and len(generate([r, s], 2)) == 2 != 4
done("grp.zoo.false-relations-force-the-order")
done("x.grp.zoo.dihedral-groups.08")

r, s = cyc([(0, 1, 2)], 5), cyc([(3, 4)], 5)            # C_6
C6 = generate([r, s], 5)
assert order(r) == 3 and order(s) == 2 and len(C6) == 6 and all(mul(g, h) == mul(h, g) for g in C6 for h in C6)
assert mul(rot(3), refl(3)) != mul(refl(3), rot(3))


def cmul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


QI, QJ = ((1j, 0), (0, -1j)), ((0, 1), (-1, 0))
ONE, MINUS = ((1, 0), (0, 1)), ((-1, 0), (0, -1))
Q8 = {ONE}
frontier = [ONE]
while frontier:
    new = []
    for g in frontier:
        for h in (QI, QJ):
            x = cmul(h, g)
            if x not in Q8:
                Q8.add(x)
                new.append(x)
    frontier = new
assert len(Q8) == 8
QJinv = cmul(QJ, cmul(QJ, QJ))
QIinv = cmul(QI, cmul(QI, QI))
assert cmul(QJ, QJinv) == ONE and cmul(QI, QIinv) == ONE
assert cmul(QI, QI) == MINUS and cmul(cmul(QI, QI), cmul(QI, QI)) == ONE          # i has order 4
assert cmul(QJ, cmul(QI, QJinv)) == QIinv and cmul(QJ, QJ) == MINUS != ONE
assert sum(1 for g in Q8 if g != ONE and cmul(g, g) == ONE) == 1
assert sum(1 for g in dn(4) if order(g) == 2) == 5
done("grp.zoo.false-order-and-two-orders-give-dihedral")

D4 = set(dn(4))
tr = cyc([(0, 1)], 4)
assert len(D4) == 8 and factorial(4) == 24 and tr not in D4
assert (tr[1], tr[2]) == (0, 2) and (0 - 2) % 4 == 2
done("grp.zoo.false-every-vertex-permutation-is-a-symmetry")

H = generate([refl(4, 0), refl(4, 2)], 4)
assert H == {rot(4, 0), rot(4, 2), refl(4, 0), refl(4, 2)} and mul(refl(4, 0), refl(4, 2)) == rot(4, 2) and order(rot(4, 2)) == 2
for p in (3, 5, 7, 11):
    assert all(len(generate([refl(p, i), refl(p, j)], p)) == 2 * p for i in range(p) for j in range(p) if i != j)
for n in range(3, 13):
    assert len(generate([refl(n, 0), refl(n, 1)], n)) == 2 * n
done("grp.zoo.false-two-reflections-always-generate-dn")

assert mul(refl(3, 0), refl(3, 1)) == rot(3, 1) and mul(refl(3, 1), refl(3, 0)) == rot(3, -1) != rot(3, 1)
assert generate([refl(3, 0), refl(3, 1)], 3) == set(dn(3))
for x in S5:
    for y in S5:
        if ORD5[x] == 2 and ORD5[y] == 2:
            assert (ORD5[mul(x, y)] <= 2) == (mul(x, y) == mul(y, x))
done("grp.zoo.false-group-generated-by-involutions-is-abelian")

# --- exercises -----------------------------------------------------------------------------
n = 7
r, sg = rot(7), refl(7)


def el7(a, k):
    return mul(power(sg, a), power(r, k % 7))


assert mul(power(r, 3), sg) == el7(1, 4)
assert mul(el7(1, 3), el7(1, 5)) == el7(0, 2)
assert inv(el7(1, 2)) == el7(1, 2)
assert mul(power(r, 5), mul(sg, mul(power(r, 3), mul(sg, mul(r, sg))))) == el7(1, 4)
assert mul(el7(1, 4), mul(power(r, 6), el7(1, 4))) == el7(0, 1)
done("x.grp.zoo.dihedral-groups.01")

r, sg = rot(8), refl(8)
assert r == cyc([(1, 2, 3, 4, 5, 6, 7, 8)], 8, 1) and sg == cyc([(2, 8), (3, 7), (4, 6)], 8, 1)
sr, rs = mul(sg, r), mul(r, sg)
assert sr == cyc([(1, 8), (2, 7), (3, 6), (4, 5)], 8, 1) and rs == cyc([(1, 2), (3, 8), (4, 7), (5, 6)], 8, 1)
assert sr == tuple((9 - j - 1) % 8 for j in range(1, 9)) and rs == tuple((3 - j - 1) % 8 for j in range(1, 9))
assert [x + 1 for x in range(8) if sg[x] == x] == [1, 5]
assert all(sr[x] != x and rs[x] != x for x in range(8)) and rs == mul(sg, power(r, 7))


def swapped_edges(p):   # edges {j, j+1} (numbers from 1) whose ends are exchanged
    m = len(p)
    return sorted(tuple(sorted((x + 1, (x + 1) % m + 1))) for x in range(m) if p[x] == (x + 1) % m and p[(x + 1) % m] == x)


assert swapped_edges(sg) == [] and swapped_edges(sr) == [(1, 8), (4, 5)] and swapped_edges(rs) == [(1, 2), (5, 6)]
done("x.grp.zoo.dihedral-groups.02")

for n in range(3, 13):
    r, sg, e = rot(n), refl(n), ident(n)
    refls = [refl(n, k) for k in range(n)]
    assert mul(r, sg) in refls                                   # (a)
    assert mul(r, sg) != mul(sg, r)                              # (b)
    assert power(mul(power(r, 2), sg), 2) == e                   # (c)
    assert all(mul(sg, mul(power(r, k), sg)) == power(r, -k) for k in range(-n, 2 * n))   # (d)
    if n <= 8:
        assert all(mul(x, mul(y, z)) in refls for x in refls for y in refls for z in refls)   # (e)
    assert (order(power(r, 2)) == n) == (n % 2 == 1)             # (f)
assert order(rot(4, 2)) == 2
done("x.grp.zoo.dihedral-groups.03 (instances n = 3..12)")

for n in range(3, 13):
    assert len({aff(n, 1, k) for k in range(n)} | {aff(n, -1, -k) for k in range(n)}) == 2 * n
assert {aff(2, 1, k) for k in range(2)} | {aff(2, -1, -k) for k in range(2)} == {(0, 1), (1, 0)}
assert aff(2, -1, 0) == ident(2)
done("x.grp.zoo.dihedral-groups.05 (instances)")

for m_ in range(2, 7):
    n = 2 * m_
    r, al, be = rot(n), aff(n, -1, 0), aff(n, -1, 1)
    assert al[0] == 0 and al[m_] == m_ and be[0] == 1 and be[1] == 0 and be[m_] == (m_ + 1) % n and be[(m_ + 1) % n] == m_
    assert be == mul(r, al) and al == mul(inv(r), be)
    assert generate([r, al], n) == generate([r, be], n) == set(dn(n))
    V = [(sin(2 * pi * k / n), cos(2 * pi * k / n)) for k in range(n)]
    mids = [((V[x][0] + V[(x + 1) % n][0]) / 2, (V[x][1] + V[(x + 1) % n][1]) / 2) for x in range(n)]
    assert all(abs(mids[x][0] - mids[y][0]) + abs(mids[x][1] - mids[y][1]) > 1e-6 for x in range(n) for y in range(x))
    assert all(abs(q[0]) + abs(q[1]) > 1e-6 for q in mids)  # no edge is a diameter
    assert [x for x in range(n) if al[x] == x] == [0, m_] and (be[0], be[1]) == (1, 0)
    assert mul(al, mul(r, al)) == inv(r) and mul(be, mul(r, be)) == inv(r)
done("x.grp.zoo.dihedral-groups.06 (instances m = 2..6)")

V4 = [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)]
r, s = V4[1], V4[2]
assert power(r, 6) == V4[0] and mul(s, s) == V4[0] and mul(s, mul(r, s)) == inv(r) and generate([r, s], 4) == set(V4)
# V_4 is the image of D_6 with kernel <rho^2>: rho -> r, sigma -> s respects the rule and has that kernel
img = {(a, k): mul(power(s, a), power(r, k)) for a, k in p_elements(6)}
m6 = pm(6)
assert all(img[m6(x, y)] == mul(img[x], img[y]) for x in img for y in img)
assert {x for x in img if img[x] == V4[0]} == {(0, 0), (0, 2), (0, 4)}
C3 = [rot(3, k) for k in range(3)]
good = [(r, s) for r in C3 for s in C3 if power(r, 6) == C3[0] and mul(s, s) == C3[0] and mul(s, mul(r, s)) == inv(r)]
assert good == [(C3[0], C3[0])]
done("x.grp.zoo.dihedral-groups.07")

for n in range(3, 14):
    signs = [sign(p) for p in dn(n)]
    assert (all(x == 1 for x in signs)) == (n % 4 == 1)
    if n % 4 != 1:
        assert signs.count(1) == n
    assert sign(rot(n)) == (-1) ** (n - 1)
done("x.grp.zoo.dihedral-groups.10 (instances n = 3..13)")

for m_ in range(1, 7):
    n = 2 * m_
    big = sorted(p_order(n, x) for x in p_elements(n))
    prod_orders = sorted(lcm(p_order(m_, g), c) for g in p_elements(m_) for c in (1, 2))
    assert (big == prod_orders) == (m_ % 2 == 1)
    if m_ % 2 == 0:
        assert max(big) == n and max(prod_orders) <= m_
    else:
        mm = pm(n)
        H = p_generate(n, [(0, 2 % n), (1, 0)])
        Z = {(0, 0), (0, m_)}
        assert len(H) == n and H == {(a, k) for a in (0, 1) for k in range(0, n, 2)}
        assert H & Z == {(0, 0)} and {mm(h, z) for h in H for z in Z} == set(p_elements(n))
        assert all(mm((0, m_), x) == mm(x, (0, m_)) for x in p_elements(n))
        assert sorted(p_order(n, h) for h in H) == sorted(p_order(m_, h) for h in p_elements(m_))
done("x.grp.zoo.dihedral-groups.12 (instances m = 1..6)")

counts = {}
for n in range(3, 11):
    E = p_elements(n)
    full = set(E)
    cnt = 0
    for i, x in enumerate(E):
        for y in E[i + 1:]:
            gens = p_generate(n, [x, y]) == full
            cnt += gens
            (a, k), (b, l) = x, y
            if a == 0 and b == 0:
                assert not gens
            elif a == 1 and b == 1:
                assert gens == (gcd(l - k, n) == 1)
            else:
                rot_exp = k if a == 0 else l
                assert gens == (gcd(rot_exp, n) == 1)
    counts[n] = cnt
    assert 2 * cnt == 3 * n * phi(n) and phi(n) % 2 == 0
assert [counts[n] for n in (3, 4, 5, 6)] == [9, 12, 30, 18]
done("x.grp.zoo.dihedral-groups.13 (exhaustive for n = 3..10)")

r, s = cyc([(1, 2, 3), (4, 5, 6, 7, 8)], 8, 1), cyc([(2, 3), (5, 8), (6, 7)], 8, 1)
assert order(r) == 15 and order(s) == 2 and mul(s, mul(r, s)) == inv(r)
assert mul(s, mul(cyc([(1, 2, 3)], 8, 1), s)) == cyc([(1, 3, 2)], 8, 1)
assert mul(s, mul(cyc([(4, 5, 6, 7, 8)], 8, 1), s)) == cyc([(4, 8, 7, 6, 5)], 8, 1)
G = generate([r, s], 8)
assert len(G) == 30 and sorted(order(g) for g in G) == sorted(p_order(15, x) for x in p_elements(15))


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield []
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


assert all(lcm(*part) != 15 for part in partitions(7))
assert any(lcm(*part) == 15 for part in partitions(8))
done("x.grp.zoo.dihedral-groups.14")

done("x.grp.zoo.dihedral-groups.16 (all pairs of involutions in S_5, asserted in the loop above)")
print("all checks passed")
