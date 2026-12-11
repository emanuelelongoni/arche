"""Checks of the concrete claims in 01-gl-and-sl.md.

Run from the cluster directory: python3 checks/gl_and_sl.py
Needs sympy. Matrices over F_p are tuples of rows with entries in range(p);
symbolic identities use sympy with exact arithmetic.
"""
from itertools import permutations, product

from sympy import Matrix, Rational, eye, simplify, symbols, zeros


# --- matrices over F_p as tuples of rows --------------------------------------------
def mat(rows, p):
    return tuple(tuple(x % p for x in r) for r in rows)


def mul(a, b, p):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def det(a, p):
    n = len(a)
    if n == 1:
        return a[0][0] % p
    return sum((-1) ** j * a[0][j] * det(tuple(r[:j] + r[j + 1:] for r in a[1:]), p) for j in range(n)) % p


def inv(a, p, group=None):
    """Inverse over F_p by row reduction (p prime); `group` is unused and kept for readability."""
    n = len(a)
    rows = [list(a[i]) + [int(i == j) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(i for i in range(col, n) if rows[i][col] % p)
        rows[col], rows[piv] = rows[piv], rows[col]
        f = pow(rows[col][col], p - 2, p)
        rows[col] = [(v * f) % p for v in rows[col]]
        for i in range(n):
            if i != col and rows[i][col]:
                c_ = rows[i][col]
                rows[i] = [(v - c_ * w_) % p for v, w_ in zip(rows[i], rows[col])]
    out = tuple(tuple(r[n:]) for r in rows)
    assert mul(a, out, p) == ident(n)
    return out


def gl(n, p):
    return [m for m in (tuple(tuple(e[i * n:(i + 1) * n]) for i in range(n)) for e in product(range(p), repeat=n * n))
            if det(m, p)]


def order(a, p):
    e, x, k = ident(len(a)), a, 1
    while x != e:
        x, k = mul(x, a, p), k + 1
    return k


def upper(a):
    return all(a[i][j] == 0 for i in range(len(a)) for j in range(i))


def lower(a):
    return all(a[i][j] == 0 for i in range(len(a)) for j in range(i + 1, len(a)))


def unitri(a):
    return upper(a) and all(a[i][i] == 1 for i in range(len(a)))


def diagonal(a):
    return upper(a) and lower(a)


def is_normal(sub, group, p):
    s = set(sub)
    return all(mul(mul(g, h, p), inv(g, p, group), p) in s for g in group for h in sub)


def E(i, j, c, n, p=None):
    """The elementary transvection I + c e_ij (indices from 1, as in the lesson)."""
    rows = [[int(r == s) for s in range(n)] for r in range(n)]
    rows[i - 1][j - 1] += c
    return mat(rows, p) if p else Matrix(rows)


def w0(n, p=None):
    rows = [[int(r + s == n - 1) for s in range(n)] for r in range(n)]
    return mat(rows, p) if p else Matrix(rows)


def done(unit, note=""):
    print("ok", unit, note)


GL2_2, GL2_3 = gl(2, 2), gl(2, 3)

# --- grp.linear.pair-two-small-matrix-groups ----------------------------------------
I2 = ident(2)
u, l, s = mat([[1, 1], [0, 1]], 2), mat([[1, 0], [1, 1]], 2), mat([[0, 1], [1, 0]], 2)
r, r2 = mat([[0, 1], [1, 1]], 2), mat([[1, 1], [1, 0]], 2)
six = [I2, u, l, s, r, r2]
assert set(six) == set(GL2_2) and len(GL2_2) == 6
assert all(det(m, 2) == 1 for m in six)
assert mul(u, l, 2) == r and mul(l, u, 2) == r2 and r != r2
assert mul(mul(u, l, 2), inv(mul(l, u, 2), 2, GL2_2), 2) == r2
A, A1 = Matrix([[1, 1], [0, 2]]), Matrix([[3, 0], [0, 1]])
assert A * A1 == Matrix([[3, 1], [0, 2]]) and A1 * A == Matrix([[3, 3], [0, 2]])
assert (A1 * A).inv() == Matrix([[Rational(1, 3), Rational(-1, 2)], [0, Rational(1, 2)]])
assert (A1 * A) * Matrix([[Rational(1, 3), Rational(-1, 2)], [0, Rational(1, 2)]]) == eye(2)
# conjugation invariants: YX = X^-1 (XY) X; traces and orders of the two products
X_, Y_ = Matrix(2, 2, symbols("xa0:4")), Matrix(2, 2, symbols("ya0:4"))
assert simplify(X_.inv() * (X_ * Y_) * X_ - Y_ * X_) == zeros(2)
assert (r[0][0] + r[1][1]) % 2 == (r2[0][0] + r2[1][1]) % 2 == 1
assert (A * A1).trace() == (A1 * A).trace() == 5
assert E(1, 2, 1, 2).trace() == E(2, 1, 1, 2).trace() == 2 and (E(1, 2, 1, 2) * E(2, 1, 1, 2)).trace() == 3
assert (A * A1).det() == (A1 * A).det() == 6
assert [(A * A1)[i, i] for i in range(2)] == [(A1 * A)[i, i] for i in range(2)] == [3, 2]
assert A * A1 * (A1 * A).inv() == Matrix([[1, -1], [0, 1]])
assert order(r, 2) == order(r2, 2) == 3
done("grp.linear.pair-two-small-matrix-groups")

# --- grp.linear.gl-non-abelian.proof-two-transvections --------------------------------
for n in range(2, 7):
    x, y = E(1, 2, 1, n), E(2, 1, 1, n)
    e11, e22 = zeros(n), zeros(n)
    e11[0, 0], e22[1, 1] = 1, 1
    assert x * y == eye(n) + (x - eye(n)) + (y - eye(n)) + e11
    assert y * x == eye(n) + (x - eye(n)) + (y - eye(n)) + e22
    for p in (2, 3, 5):
        assert mul(E(1, 2, 1, n, p), E(2, 1, 1, n, p), p) != mul(E(2, 1, 1, n, p), E(1, 2, 1, n, p), p)
# the remark: GL_2(F_2) has three elements of order 2; with I they are 4 elements, and 4 does not divide 6
inv2 = [m for m in GL2_2 if order(m, 2) == 2]
assert len(inv2) == 3 and 6 % (len(inv2) + 1) != 0
# the same count over F_3 (14 solutions of x^2 = I, not dividing 48) and F_5 (32, dividing 480)
sq3 = [m for m in GL2_3 if mul(m, m, 3) == ident(2)]
minus_I, refl3 = mat([[-1, 0], [0, -1]], 3), mat([[1, 0], [0, -1]], 3)
conj_refl3 = {mul(mul(m, refl3, 3), inv(m, 3), 3) for m in GL2_3}
assert len(conj_refl3) == 12 and set(sq3) == {ident(2), minus_I} | conj_refl3 and len(sq3) == 14
assert len(GL2_3) == 48 and 48 % 14 != 0
GL2_5_ = gl(2, 5)
sq5 = [m for m in GL2_5_ if mul(m, m, 5) == ident(2)]
assert len(GL2_5_) == 480 and len(sq5) == 32 and 480 % 32 == 0
done("grp.linear.gl-non-abelian.proof-two-transvections", "(n = 2..6 over Z, F_2, F_3, F_5)")

# --- grp.linear.eg-gl2-f2 ------------------------------------------------------------
assert [order(m, 2) for m in six] == [1, 2, 2, 2, 3, 3]
assert len(list(product(range(2), repeat=4))) == 16
assert sorted(m for m in (tuple(tuple(e[i * 2:(i + 1) * 2]) for i in range(2)) for e in product(range(2), repeat=4))
              if (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 2 == 1) == sorted(six)
assert mul(r, r, 2) == r2 and mul(mul(u, l, 2), u, 2) == s
SL2_2 = [m for m in GL2_2 if det(m, 2) == 1]
assert SL2_2 == GL2_2
assert {m for m in GL2_2 if upper(m)} == {I2, u} and [m for m in GL2_2 if diagonal(m)] == [I2]
done("grp.linear.eg-gl2-f2")

# --- grp.linear.eg-real-upper-triangular-2x2 ------------------------------------------
a, b, d, a1, b1, d1, x, c = symbols("a b d a1 b1 d1 x c", nonzero=True)
g, g1 = Matrix([[a, b], [0, d]]), Matrix([[a1, b1], [0, d1]])
assert g * g1 == Matrix([[a * a1, a * b1 + b * d1], [0, d * d1]])
assert simplify(g.inv() - Matrix([[1 / a, -b / (a * d)], [0, 1 / d]])) == zeros(2)
assert (g1 * g)[0, 1] == a1 * b + b1 * d
assert g.subs({a: 1, b: 1, d: 2}) == Matrix([[1, 1], [0, 2]]) and g1.subs({a1: 3, b1: 0, d1: 1}) == Matrix([[3, 0], [0, 1]])
done("grp.linear.eg-real-upper-triangular-2x2")

# --- grp.linear.eg-integer-matrices ---------------------------------------------------
assert Matrix([[2, 0], [0, 1]]).inv() == Matrix([[Rational(1, 2), 0], [0, 1]])
assert Matrix([[2, 1], [1, 1]]).inv() == Matrix([[1, -1], [-1, 2]]) and Matrix([[2, 1], [1, 1]]).det() == 1
p11, p12, p21, p22 = symbols("p11 p12 p21 p22")
P = Matrix([[p11, p12], [p21, p22]])
assert P * Matrix([[p22, -p12], [-p21, p11]]) == P.det() * eye(2)
# in F_2 x F_2 (coordinatewise operations) the only unit is (1, 1)
ring = list(product(range(2), repeat=2))
units = [x_ for x_ in ring if any(((x_[0] * y_[0]) % 2, (x_[1] * y_[1]) % 2) == (1, 1) for y_ in ring)]
assert units == [(1, 1)]
done("grp.linear.eg-integer-matrices")

# --- grp.linear.unitriangular-normal-in-triangular (the 2 x 2 formula) -----------------
U2 = Matrix([[1, x], [0, 1]])
conj = simplify(g * U2 * g.inv())
assert conj == Matrix([[1, a * x / d], [0, 1]])
assert simplify(g * U2 - Matrix([[a, a * x + b], [0, d]])) == zeros(2)
done("grp.linear.unitriangular-normal-in-triangular", "(the formula for n = 2)")
done("grp.linear.unitriangular-normal-in-triangular.proof-conjugation-formula", "(the products for n = 2)")

# --- instances of the theorems: GL_2(F_2) and GL_2(F_3) and their subgroups --------------
SL2_3 = [m for m in GL2_3 if det(m, 3) == 1]
B2_3 = [m for m in GL2_3 if upper(m)]
U2_3 = [m for m in GL2_3 if unitri(m)]
T2_3 = [m for m in GL2_3 if diagonal(m)]
assert (len(GL2_3), len(SL2_3), len(B2_3), len(U2_3), len(T2_3)) == (48, 24, 12, 3, 4)
assert is_normal(SL2_2, GL2_2, 2) and is_normal(SL2_3, GL2_3, 3)
assert is_normal(U2_3, B2_3, 3) and not is_normal(T2_3, B2_3, 3) and not is_normal(B2_3, GL2_3, 3)
D2_3 = [m for m in T2_3 if m[1][1] == 1]
assert set(D2_3) & set(SL2_3) == {ident(2)} and len(SL2_3) * len(D2_3) == len(GL2_3)
assert {mul(s_, d_, 3) for s_ in SL2_3 for d_ in D2_3} == set(GL2_3)
assert not is_normal(D2_3, GL2_3, 3)
assert {mul(u_, t_, 3) for u_ in U2_3 for t_ in T2_3} == set(B2_3) and set(U2_3) & set(T2_3) == {ident(2)}
# the diagonal map B -> (F^*)^2 is a homomorphism with kernel U
assert all((mul(m, k, 3)[0][0], mul(m, k, 3)[1][1]) == (m[0][0] * k[0][0] % 3, m[1][1] * k[1][1] % 3)
           for m in B2_3 for k in B2_3)
done("grp.linear.sl-normal-in-gl", "(instances over F_2 and F_3 only)")
# the remark comparing the proofs: (t u t^-1)_ij = t_i u_ij / t_j, for n = 3
tt = symbols("t1:4", nonzero=True)
uu = Matrix(3, 3, lambda i, j: 1 if i == j else (symbols(f"u{i}{j}") if i < j else 0))
tu = Matrix.diag(*tt) * uu * Matrix.diag(*tt).inv()
assert all(simplify(tu[i, j] - tt[i] * uu[i, j] / tt[j]) == 0 for i in range(3) for j in range(3))
done("grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal", "(instance over F_3 only)")

# --- grp.linear.false-all-matrices-form-a-group -----------------------------------------
e11m, e12m = Matrix([[1, 0], [0, 0]]), Matrix([[0, 1], [0, 0]])
assert e11m.det() == 0 and e12m * e12m == zeros(2) and e12m != zeros(2)
done("grp.linear.false-all-matrices-form-a-group")

# --- grp.linear.false-diagonal-normal-in-triangular -------------------------------------
t = Matrix([[a, 0], [0, d]])
assert E(1, 2, 1, 2) * t * E(1, 2, 1, 2).inv() == Matrix([[a, d - a], [0, d]])
B2_2 = [m for m in GL2_2 if upper(m)]
T2_2 = [m for m in GL2_2 if diagonal(m)]
assert len(T2_2) == 1 and is_normal(T2_2, B2_2, 2)
assert mul(mul(E(1, 2, 1, 2, 3), mat([[1, 0], [0, 2]], 3), 3), E(1, 2, 2, 2, 3), 3) == mat([[1, 1], [0, 2]], 3)
GL3_2 = gl(3, 2)
assert len(GL3_2) == 168
B3_2 = [m for m in GL3_2 if upper(m)]
GL3_3 = gl(3, 3)
B3_3 = [m for m in GL3_3 if upper(m)]
T3_3 = [m for m in B3_3 if diagonal(m)]
assert not is_normal(T3_3, B3_3, 3)
done("grp.linear.false-diagonal-normal-in-triangular")

# --- grp.linear.false-triangular-normal-in-gl -------------------------------------------
assert w0(2) * E(1, 2, 1, 2) * w0(2).inv() == E(2, 1, 1, 2)
q = Matrix(3, 3, symbols("q0:9"))
assert w0(3) * q * w0(3).inv() == Matrix(3, 3, lambda i, j: q[2 - i, 2 - j])
assert w0(3) == w0(3).inv()
assert not is_normal(B2_3, GL2_3, 3) and not is_normal(B3_2, GL3_2, 2)
done("grp.linear.false-triangular-normal-in-gl")

# --- grp.linear.false-triangular-group-always-non-abelian --------------------------------
comm = lambda G, p: all(mul(m, k, p) == mul(k, m, p) for m in G for k in G)
assert len(B2_2) == 2 and comm(B2_2, 2)
assert not comm(B2_3, 3) and not comm(B3_2, 2)
assert E(1, 2, 1, 3) * E(2, 3, 1, 3) - E(2, 3, 1, 3) * E(1, 2, 1, 3) == Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]])
da = Matrix([[a, 0], [0, 1]])
assert da * E(1, 2, 1, 2) == Matrix([[a, a], [0, 1]]) and E(1, 2, 1, 2) * da == Matrix([[a, 1], [0, 1]])
B2_5 = [m for m in gl(2, 5) if upper(m)]
assert not comm(B2_5, 5) and not comm([m for m in gl(2, 7) if upper(m)], 7)
done("grp.linear.false-triangular-group-always-non-abelian")

# --- x.grp.linear.gl-and-sl.01 --------------------------------------------------------
dd = [symbols(f"d{i}") for i in range(3)]
ee = [symbols(f"f{i}") for i in range(3)]
Dm, Em = Matrix.diag(*dd), Matrix.diag(*ee)
assert Dm * Em == Matrix.diag(*[dd[i] * ee[i] for i in range(3)]) == Em * Dm
assert Dm + Em == Matrix.diag(*[dd[i] + ee[i] for i in range(3)])
done("x.grp.linear.gl-and-sl.01", "(instances only: the unit is not marked script)")

# --- x.grp.linear.gl-and-sl.02 --------------------------------------------------------
L = Matrix([[q[0], 0, 0], [q[3], q[4], 0], [q[6], q[7], q[8]]])
assert (w0(3) * L * w0(3).inv()).is_upper
L2 = Matrix([[ee[0], 0, 0], [q[1], ee[1], 0], [q[2], q[5], ee[2]]])
assert (L * L2).is_lower
assert simplify(L.inv()).is_lower
done("x.grp.linear.gl-and-sl.02", "(instances only: the unit is not marked script)")

# --- x.grp.linear.gl-and-sl.03 --------------------------------------------------------
gg = mat([[1, 1], [0, 2]], 3)
assert mul(gg, gg, 3) == ident(2)
assert mul(mul(gg, E(1, 2, 1, 2, 3), 3), inv(gg, 3, GL2_3), 3) == E(1, 2, 2, 2, 3)
cls = {mul(mul(m, E(1, 2, 1, 2, 3), 3), inv(m, 3, GL2_3), 3) for m in B2_3}
assert cls == {E(1, 2, 1, 2, 3), E(1, 2, 2, 2, 3)}
cent = [m for m in B2_3 if mul(m, E(1, 2, 1, 2, 3), 3) == mul(E(1, 2, 1, 2, 3), m, 3)]
assert len(cent) == 6 and all(m[0][0] == m[1][1] for m in cent)
done("x.grp.linear.gl-and-sl.03")

# --- x.grp.linear.gl-and-sl.04 --------------------------------------------------------
assert simplify(g * U2 - Matrix([[a, a * x + b], [0, d]])) == zeros(2)
assert simplify(Matrix([[a, a * x + b], [0, d]]) * Matrix([[1 / a, -b / (a * d)], [0, 1 / d]])
                - Matrix([[1, a * x / d], [0, 1]])) == zeros(2)
done("x.grp.linear.gl-and-sl.04")

# --- x.grp.linear.gl-and-sl.05 --------------------------------------------------------
h = Matrix([[Rational(1, 2), 0], [0, 2]])
assert h.det() == 1 and h * E(1, 2, 1, 2) * h.inv() == Matrix([[1, Rational(1, 4)], [0, 1]])
done("x.grp.linear.gl-and-sl.05")

# --- x.grp.linear.gl-and-sl.06 --------------------------------------------------------
m3 = Matrix(3, 3, symbols("m0:9"))
dist = Matrix.diag(*dd)
diff = m3 * dist - dist * m3
assert all(simplify(diff[i, j] - m3[i, j] * (dd[j] - dd[i])) == 0 for i in range(3) for j in range(3))
cent = [m for m in GL2_3 if mul(m, mat([[1, 0], [0, 2]], 3), 3) == mul(mat([[1, 0], [0, 2]], 3), m, 3)]
assert set(cent) == set(T2_3) and len(cent) == 4
D112 = mat([[1, 0, 0], [0, 1, 0], [0, 0, 2]], 3)
cent = [m for m in GL3_3 if mul(m, D112, 3) == mul(D112, m, 3)]
assert len(cent) == 48 * 2 and all(m[0][2] == m[1][2] == m[2][0] == m[2][1] == 0 for m in cent)
# (b) over R, symbolically: A diag(1, 1, 2) = diag(1, 1, 2) A exactly when a13 = a23 = a31 = a32 = 0
D112R = Matrix.diag(1, 1, 2)
eqs = m3 * D112R - D112R * m3
assert {(i, j): eqs[i, j] for i in range(3) for j in range(3) if eqs[i, j] != 0} == \
    {(0, 2): m3[0, 2], (1, 2): m3[1, 2], (2, 0): -m3[2, 0], (2, 1): -m3[2, 1]}
blk = lambda M_: M_.subs({M_[0, 2]: 0, M_[1, 2]: 0, M_[2, 0]: 0, M_[2, 1]: 0})
bA, bB = blk(m3), blk(Matrix(3, 3, symbols("n0:9")))
assert simplify(bA.det() - bA[:2, :2].det() * bA[2, 2]) == 0
assert (bA * bB).expand() == Matrix.diag(bA[:2, :2] * bB[:2, :2], Matrix([[bA[2, 2] * bB[2, 2]]])).expand()
done("x.grp.linear.gl-and-sl.06")

# --- x.grp.linear.gl-and-sl.07 --------------------------------------------------------
Z2_3 = [mat([[c_, 0], [0, c_]], 3) for c_ in (1, 2)]
assert mat([[2, 0], [0, 2]], 3) in SL2_3
SZ = {mul(s_, z_, 3) for s_ in SL2_3 for z_ in Z2_3}
assert len(SZ) == 24 and {det(m, 3) for m in SZ} == {1} and det(mat([[2, 0], [0, 1]], 3), 3) == 2
cc = symbols("cc", positive=True)
assert (cc * eye(3)).det() == cc ** 3
assert Matrix.diag(-1, -1).det() == 1
done("x.grp.linear.gl-and-sl.07")

# --- x.grp.linear.gl-and-sl.08 --------------------------------------------------------
def span(vectors, p):
    n = len(vectors[0]) if vectors else 3
    out = set()
    for coeffs in product(range(p), repeat=len(vectors)):
        out.add(tuple(sum(c_ * v[i] for c_, v in zip(coeffs, vectors)) % p for i in range(n)))
    return frozenset(out)


def apply(m, v, p):
    return tuple(sum(m[i][k] * v[k] for k in range(len(v))) % p for i in range(len(v)))


for n, p, G in ((3, 2, GL3_2), (2, 3, GL2_3), (3, 3, GL3_3)):
    basis = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    std = [span(basis[:k], p) for k in range(1, n)]
    opp = [span(basis[n - k:], p) for k in range(1, n)]
    stab = lambda flag: [m for m in G if all(frozenset(apply(m, v, p) for v in V) == V for V in flag)]
    assert set(stab(std)) == {m for m in G if upper(m)}
    assert set(stab(opp)) == {m for m in G if lower(m)}
    W = w0(n, p)
    assert {mul(mul(W, m, p), W, p) for m in G if upper(m)} == {m for m in G if lower(m)}
done("x.grp.linear.gl-and-sl.08", "(instances only: the unit is not marked script)")

# --- x.grp.linear.gl-and-sl.09 --------------------------------------------------------
X2 = Matrix(2, 2, symbols("y0:4"))
Y2 = Matrix(2, 2, symbols("z0:4"))
emb = lambda M: Matrix.diag(M, Matrix([[1 / M.det()]]))
assert simplify(emb(X2).det()) == 1
assert simplify(emb(X2 * Y2) - emb(X2) * emb(Y2)) == zeros(3)
done("x.grp.linear.gl-and-sl.09", "(instances only: the unit is not marked script)")

# --- x.grp.linear.gl-and-sl.10 --------------------------------------------------------
def pm(w):
    n = len(w)
    return Matrix(n, n, lambda i, j: int(i == w[j]))


def sign(w):
    return (-1) ** sum(1 for i in range(len(w)) for j in range(i + 1, len(w)) if w[i] > w[j])


for n in (2, 3, 4):
    perms = list(permutations(range(n)))
    for w in perms:
        assert all(pm(w) * Matrix([int(i == j) for i in range(n)]) == Matrix([int(i == w[j]) for i in range(n)])
                   for j in range(n))
        assert pm(w).det() == sign(w)
        for v in perms:
            wv = tuple(w[v[i]] for i in range(n))
            assert pm(w) * pm(v) == pm(wv)
    assert len({tuple(pm(w)) for w in perms}) == len(perms)
done("x.grp.linear.gl-and-sl.10", "(instances only: the unit is not marked script)")

# --- x.grp.linear.gl-and-sl.11 --------------------------------------------------------
x1, y1, x2, y2 = symbols("x1 y1 x2 y2", real=True)
M = lambda re, im: Matrix([[re, -im], [im, re]])
assert (M(x1, y1) * M(x2, y2)).expand() == M(x1 * x2 - y1 * y2, x1 * y2 + y1 * x2).expand()
assert M(x1, y1).det() == x1 ** 2 + y1 ** 2
done("x.grp.linear.gl-and-sl.11")

# --- x.grp.linear.gl-and-sl.12 --------------------------------------------------------
e21m = Matrix([[0, 0], [1, 0]])
assert e21m * e21m == zeros(2) and not e21m.is_upper
assert w0(2) * E(1, 2, 1, 2) * w0(2).inv() == E(2, 1, 1, 2) and not E(2, 1, 1, 2).is_upper
for n in range(2, 7):
    e21n = zeros(n)
    e21n[1, 0] = 1
    assert e21n * e21n == zeros(n) and not e21n.is_upper
    sw = Matrix(n, n, lambda i, j: 1 if (int(i), int(j)) in ((0, 1), (1, 0)) or (i == j and i > 1) else 0)
    assert sw * sw == eye(n) and sw * E(1, 2, 1, n) * sw.inv() == E(2, 1, 1, n)
    assert (E(1, 2, 1, n) * E(2, 1, 1, n)).trace() == n + 1
done("x.grp.linear.gl-and-sl.12")

# --- x.grp.linear.gl-and-sl.13 --------------------------------------------------------
bb = Matrix(3, 3, lambda i, j: symbols(f"b{i}{j}") if i <= j else 0)
cm = Matrix(3, 3, lambda i, j: symbols(f"c{i}{j}") if i <= j else 0)
prod = bb * cm
assert all(prod[i, i] == bb[i, i] * cm[i, i] for i in range(3)) and prod.is_upper
assert simplify(bb.det() - bb[0, 0] * bb[1, 1] * bb[2, 2]) == 0
done("x.grp.linear.gl-and-sl.13", "(instances only: the unit is not marked script)")

# --- x.grp.linear.gl-and-sl.14 --------------------------------------------------------
J = Matrix([[0, 1], [-1, 0]])
aa, bq, cq = symbols("aa bq cq", nonzero=True)
S = Matrix([[aa, bq], [cq, (1 + bq * cq) / aa]])
assert simplify(S.det()) == 1
assert simplify(J * S * J.inv() - S.T.inv()) == zeros(2) and J.det() == 1
theta = lambda M_: M_.T.inv()
assert simplify(theta(X2 * Y2) - theta(X2) * theta(Y2)) == zeros(2)
assert simplify(theta(X2).det() - 1 / X2.det()) == 0
assert theta(g).is_lower and simplify(theta(theta(X2)) - X2) == zeros(2)
# theta(A) = (det A)^-1 J A J^-1 on all of GL_2
assert simplify(theta(X2) - (J * X2 * J.inv()) / X2.det()) == zeros(2)
# traces: theta is not inner on GL_2(F_3) or GL_3(F_2); it is conjugation by J on GL_2(F_2)
A3 = mat([[1, 1], [1, 0]], 3)
assert inv(A3, 3) == mat([[0, 1], [1, 2]], 3) and (A3[0][0] + A3[1][1]) % 3 == 1
assert (inv(A3, 3)[0][0] + inv(A3, 3)[1][1]) % 3 == 2
A2 = mat([[0, 0, 1], [1, 0, 1], [0, 1, 0]], 2)
assert inv(A2, 2) == mat([[1, 1, 0], [0, 0, 1], [1, 0, 0]], 2)
assert sum(A2[i][i] for i in range(3)) % 2 == 0 and sum(inv(A2, 2)[i][i] for i in range(3)) % 2 == 1
def theta_p(m, p):
    return tuple(zip(*inv(m, p)))
for G, p, expect in ((GL2_3, 3, False), (GL3_2, 2, False), (GL2_2, 2, True)):
    iv = {m: inv(m, p) for m in G}
    th = {m: theta_p(m, p) for m in G}
    inner = [X for X in G if all(mul(mul(X, m, p), iv[X], p) == th[m] for m in G)]
    assert bool(inner) == expect
    if expect:
        assert mat([[0, 1], [-1, 0]], 2) in inner
# theta is the identity on GL_1(F_2) and GL_1(F_3), hence inner there
for p in (2, 3):
    assert all(theta_p(m, p) == m for m in gl(1, p))
GL2_5 = gl(2, 5)
assert all(det(mul(mul(m, mat([[2, 0], [0, 1]], 5), 5), inv(m, 5, GL2_5), 5), 5) == 2 for m in GL2_5)
assert det(mat([[3, 0], [0, 1]], 5), 5) == 3 and (2 * 3) % 5 == 1
done("x.grp.linear.gl-and-sl.14")

# --- x.grp.linear.gl-and-sl.15 --------------------------------------------------------
def unitriangular_group(n, p):
    slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for vals in product(range(p), repeat=len(slots)):
        rows = [[int(i == j) for j in range(n)] for i in range(n)]
        for (i, j), v in zip(slots, vals):
            rows[i][j] = v
        yield mat(rows, p)


def predicted(n, p):
    k = 1
    while k < n:
        k *= p
    return k


for n, p in ((2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (3, 5), (4, 2), (4, 3), (5, 2)):
    orders = {order(m, p) for m in unitriangular_group(n, p)}
    assert max(orders) == predicted(n, p)
    assert all(o == 1 or (o % p == 0 and o & (o - 1) == 0 if p == 2 else o in (p, p ** 2, p ** 3)) for o in orders)
    if n == 2:
        assert orders == {1, p}
    if n == 3:
        assert orders == ({1, 2, 4} if p == 2 else {1, p})
for p in (2, 3):
    elts = list(unitriangular_group(3, p))
    if p == 2:
        assert sorted(order(m, 2) for m in elts) == [1, 2, 2, 2, 2, 2, 4, 4]
        assert {m for m in elts if order(m, 2) == 4} == {m for m in elts if m[0][1] == 1 and m[1][2] == 1}
N0 = Matrix(5, 5, lambda i, j: int(j == i + 1))
assert all((N0 ** m) != zeros(5) for m in range(1, 5)) and N0 ** 5 == zeros(5)
done("x.grp.linear.gl-and-sl.15", "(n <= 5, p <= 5)")

# --- x.grp.linear.gl-and-sl.16 --------------------------------------------------------
def inverses(G, p):
    return {m: inv(m, p) for m in G}


for n, p, G in ((2, 3, GL2_3), (2, 5, GL2_5), (3, 2, GL3_2), (3, 3, GL3_3)):
    Un = set(unitriangular_group(n, p))
    gens = [E(i, j, 1, n, p) for i in range(1, n + 1) for j in range(i + 1, n + 1)]
    iv = inverses(G, p)
    # g normalises U exactly when it conjugates each generator E_ij(1), i < j, into U
    norm = {m for m in G if all(mul(mul(m, k, p), iv[m], p) in Un for k in gens)}
    assert norm == {m for m in G if upper(m)}
    if len(G) < 200:   # the full condition gU g^-1 = U agrees with the test on generators
        assert norm == {m for m in G if {mul(mul(m, k, p), iv[m], p) for k in Un} == Un}
# the fixed spaces: W_0 = 0 and W_k = vectors v with (u - I)v in W_(k-1) for every u in U; then W_k = V_k
for n, p in ((3, 2), (4, 2), (3, 3)):
    Un = list(unitriangular_group(n, p))
    vecs = list(product(range(p), repeat=n))
    W = {tuple([0] * n)}
    for k in range(1, n + 1):
        W = {v for v in vecs if all(tuple((a_ - b_) % p for a_, b_ in zip(apply(m, v, p), v)) in W for m in Un)}
        assert W == {v for v in vecs if all(v[j] == 0 for j in range(k, n))}
done("x.grp.linear.gl-and-sl.16", "(instances only: GL_2(F_3), GL_2(F_5), GL_3(F_2), GL_3(F_3); not marked script)")
