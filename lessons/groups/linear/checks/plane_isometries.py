"""Checks of the concrete claims in 13-plane-isometries.md.

Run from the cluster directory: python3 checks/plane_isometries.py
Needs sympy. Everything is exact: symbolic angles, rational points, sqrt.

An isometry x -> A x + a is stored as the pair (A, a), with A a 2 x 2 sympy Matrix and a a
column vector. The lesson's product fg means "first g, then f", so
(A, a)(B, b) = (AB, A b + a).
"""
import itertools

import sympy as sp
from sympy import Matrix, Rational, cos, pi, sin, sqrt

theta, phi, alpha, p, q, t, lam, mu = sp.symbols("theta phi alpha p q t lambda mu", real=True)
a1, a2, b1, b2, c1, c2, x1, x2, y1, y2 = sp.symbols("a1 a2 b1 b2 c1 c2 x1 x2 y1 y2", real=True)

I2 = sp.eye(2)
Z = Matrix([0, 0])
e1, e2 = Matrix([1, 0]), Matrix([0, 1])
X = Matrix([x1, x2])


def is_zero(expr):
    """Exact zero test for an expression in sines and cosines of symbolic angles."""
    e = sp.simplify(sp.expand_trig(sp.expand(expr)))
    if e == 0:
        return True
    return sp.simplify(sp.expand(sp.expand_trig(expr).rewrite(sp.exp))) == 0


def mat_eq(m, n):
    return all(is_zero(u - v) for u, v in zip(m, n))


def iso_eq(f, g):
    return mat_eq(f[0], g[0]) and mat_eq(f[1], g[1])


def Rot(x):
    return Matrix([[cos(x), -sin(x)], [sin(x), cos(x)]])


def Ref(x):
    return Matrix([[cos(2 * x), sin(2 * x)], [sin(2 * x), -cos(2 * x)]])


def lin(A):
    return (A, Z)


def tr(a):
    return (I2, Matrix(a))


def comp(*fs):
    """The lesson's product f1 f2 ... fn: apply fn first and f1 last."""
    A, a = fs[-1]
    for B, b in reversed(fs[:-1]):
        A, a = B * A, B * a + b
    return (A, a)


def apply(f, x):
    return f[0] * Matrix(x) + f[1]


def inverse(f):
    Ai = f[0].inv()
    return (Ai, -Ai * f[1])


def sq(v):
    return (v.T * v)[0]


def done(unit):
    print("ok", unit)


# --- grp.linear.pair-quarter-turn-and-mirror-off-the-origin ---------------------
f = (Rot(pi / 2), Matrix([1, 0]))
assert apply(f, Z) == Matrix([1, 0]) and apply(f, e1) == Matrix([1, 1]) and apply(f, e2) == Matrix([0, 0])
assert apply(f, e1) - apply(f, Z) == Matrix([0, 1]) and apply(f, e2) - apply(f, Z) == Matrix([-1, 0])
assert Rot(pi / 2) * e1 == Matrix([0, 1]) and Rot(pi / 2) * e2 == Matrix([-1, 0])
half = Matrix([Rational(1, 2), Rational(1, 2)])
assert apply(f, half) == half
sol = sp.solve(list(apply(f, X) - X), [x1, x2], dict=True)
assert sol == [{x1: Rational(1, 2), x2: Rational(1, 2)}]                       # the only fixed point
g = lambda v: Matrix([2 - v[0], v[1]])                                          # reflection in x = 1
assert g(Z) == Matrix([2, 0]) and g(e1) == Matrix([1, 0]) and g(e2) == Matrix([2, 1])
assert g(e1) - g(Z) == Matrix([-1, 0]) and g(e2) - g(Z) == Matrix([0, 1])
assert Ref(pi / 2) == Matrix([[-1, 0], [0, 1]])
assert apply((Ref(pi / 2), Matrix([2, 0])), X) == g(X)
assert all(g(Matrix([1, y])) == Matrix([1, y]) for y in (y1, 0, 3))          # the mirror x = 1 is fixed
# the centre is read off from the translation: (I - Rot(pi/2)) c = (1, 0) has the one solution c = (1/2, 1/2)
assert (I2 - Rot(pi / 2)) * half == Matrix([1, 0]) and (I2 - Rot(pi / 2)).det() != 0
assert Matrix([2, 0]) == 2 * Matrix([1, 0])                                     # twice the step from 0 to the mirror
done("grp.linear.pair-quarter-turn-and-mirror-off-the-origin")

# --- grp.linear.plane-isometry ---------------------------------------------------------
assert tr([a1, a2])[1] == Matrix([a1, a2]) and apply(tr([a1, a2]), Z) == Matrix([a1, a2])
assert sq(apply(tr([a1, a2]), X) - apply(tr([a1, a2]), Matrix([y1, y2]))) == sq(X - Matrix([y1, y2]))
done("grp.linear.plane-isometry")

# --- grp.linear.right-angle-by-distance -------------------------------------------------
A_, B_ = Matrix([a1, a2]), Matrix([b1, b2])
assert sp.expand(sq(A_ - B_) - (sq(A_) + sq(B_) - 2 * (A_.T * B_)[0])) == 0
# for unit vectors, d(a, b)^2 = 2 - 2 a.b, so d = sqrt 2 exactly when a.b = 0
ua, ub = Matrix([cos(alpha), sin(alpha)]), Matrix([cos(t), sin(t)])
assert is_zero(sq(ua - ub) - (2 - 2 * (ua.T * ub)[0]))
assert sq(e1 - e2) == 2 and sqrt(sq(e1 - e2)) == sqrt(2)
done("grp.linear.right-angle-by-distance")

# --- grp.linear.isometry-determined-by-three-points --------------------------------------
# a point is recovered from its distances to 0, e_1, e_2
assert sp.expand((sq(X) + 1 - sq(X - e1)) / 2 - x1) == 0
assert sp.expand((sq(X) + 1 - sq(X - e2)) / 2 - x2) == 0
# the points equidistant from y and z satisfy 2 w.(z - y) = |z|^2 - |y|^2
W, Y, Zv = Matrix([c1, c2]), Matrix([y1, y2]), Matrix([b1, b2])
assert sp.expand(sq(W - Y) - sq(W - Zv) - (2 * (W.T * (Zv - Y))[0] - sq(Zv) + sq(Y))) == 0
# three points at mutual distances 1, 1, sqrt 2 are not on a line: no distance is the sum of the other two
for d1, d2, d3 in itertools.permutations([1, 1, sqrt(2)]):
    assert sp.simplify(d1 - (d2 + d3)) != 0
done("grp.linear.isometry-determined-by-three-points")

# --- grp.linear.o2-rotations-and-reflections ---------------------------------------------
for M in (Rot(theta), Ref(phi)):
    assert mat_eq(M.T * M, I2)                                                 # orthonormal columns
assert is_zero(Rot(theta).det() - 1) and is_zero(Ref(phi).det() + 1)
assert mat_eq(Ref(phi), Rot(2 * phi) * Ref(0)) and Ref(0) == Matrix([[1, 0], [0, -1]])
assert mat_eq(Ref(phi + pi), Ref(phi)) and mat_eq(Rot(theta + 2 * pi), Rot(theta))
# the columns of Rot(theta) and of Ref(theta/2): (cos, sin) then +-(-sin, cos)
assert mat_eq(Rot(theta)[:, 1], Matrix([-sin(theta), cos(theta)]))
assert mat_eq(Ref(theta / 2)[:, 0], Matrix([cos(theta), sin(theta)]))
assert mat_eq(Ref(theta / 2)[:, 1], Matrix([sin(theta), -cos(theta)]))
# polarisation: x.y = (|x|^2 + |y|^2 - |x - y|^2) / 2
assert sp.expand((X.T * Y)[0] - (sq(X) + sq(Y) - sq(X - Y)) / 2) == 0
# a unit vector u perpendicular to (cos t, sin t) is +-(-sin t, cos t): its coordinates in that basis
u1v, u2v = Matrix([cos(t), sin(t)]), Matrix([-sin(t), cos(t)])
assert is_zero((u1v.T * u2v)[0]) and is_zero(sq(u2v) - 1)
assert mat_eq(Matrix.hstack(u1v, u2v).T * Matrix.hstack(u1v, u2v), I2)
done("grp.linear.o2-rotations-and-reflections")

# --- grp.linear.rotation-reflection-rules -------------------------------------------------
assert mat_eq(Rot(theta) * Rot(phi), Rot(theta + phi))
assert mat_eq(Ref(p) * Ref(q), Rot(2 * (p - q)))
assert mat_eq(Ref(p) * Rot(t) * Ref(p), Rot(-t))
assert mat_eq(Ref(0) * Rot(t) * Ref(0), Rot(-t))
assert mat_eq(Ref(p) * Ref(p), I2) and mat_eq(Rot(theta) * Rot(-theta), I2)
assert Ref(0) * Rot(pi / 2) != Rot(pi / 2) * Ref(0)                          # O_2 is not abelian
assert Ref(0) * Rot(pi / 2) == Ref(-pi / 4) and Rot(pi / 2) * Ref(0) == Ref(pi / 4)
# complex numbers: Rot(t) z = e^{it} z and Ref(p) z = e^{2ip} conj(z)
zx, zy = sp.symbols("zx zy", real=True)
z = zx + sp.I * zy
as_c = lambda v: sp.expand(v[0] + sp.I * v[1])
assert is_zero(as_c(Rot(t) * Matrix([zx, zy])) - sp.exp(sp.I * t) * z)
assert is_zero(as_c(Ref(p) * Matrix([zx, zy])) - sp.exp(2 * sp.I * p) * sp.conjugate(z))
done("grp.linear.rotation-reflection-rules")

# --- grp.linear.rotation-reflection-rules.proof-work-in-the-complex-numbers --------------
a_, b_ = sp.symbols("a_ b_", real=True)
E = lambda x: sp.exp(sp.I * x)
assert is_zero(as_c(Rot(t) * Matrix([zx, zy])) - E(t) * z)                     # Rot(t) is z -> e^{it} z
assert is_zero(as_c(Ref(p) * Matrix([zx, zy])) - E(2 * p) * sp.conjugate(z))    # Ref(p) is z -> e^{2ip} conj z
assert sp.simplify(sp.conjugate(E(t)) - E(-t)) == 0
assert is_zero(E(a_) * E(b_) * z - E(a_ + b_) * z)
assert is_zero(E(2 * p) * sp.conjugate(E(2 * q) * sp.conjugate(z)) - E(2 * (p - q)) * z)
assert is_zero(E(2 * p) * sp.conjugate(E(t) * E(2 * p) * sp.conjugate(z)) - E(-t) * z)
done("grp.linear.rotation-reflection-rules.proof-work-in-the-complex-numbers")

# --- grp.linear.euclidean-group-decomposition ---------------------------------------------
F = (Matrix([[sp.Symbol("m11"), sp.Symbol("m12")], [sp.Symbol("m21"), sp.Symbol("m22")]]), Matrix([a1, a2]))
S = comp(tr([-a1, -a2]), F)
assert apply(S, Z) == Z and S[0] == F[0]                                       # t_(-a) f fixes 0
assert comp(tr([a1, a2]), S) == F                                              # and f = t_a (t_(-a) f)
for s in (lin(Rot(theta)), lin(Ref(phi))):
    fa = comp(tr([a1, a2]), s)
    assert iso_eq(comp(fa, inverse(fa)), (I2, Z)) and iso_eq(comp(inverse(fa), fa), (I2, Z))
    assert iso_eq(inverse(fa), comp(inverse(s), tr([-a1, -a2])))               # (t_a s)^(-1) = s^(-1) t_(-a)
assert comp(tr([a1, a2]), tr([b1, b2])) == tr([a1 + b1, a2 + b2])
done("grp.linear.euclidean-group-decomposition")

# --- grp.linear.translations-normal-in-euclidean-group ------------------------------------
A_vec = Matrix([a1, a2])
for M in (Rot(theta), Ref(phi)):
    s = lin(M)
    assert iso_eq(comp(s, tr(A_vec), inverse(s)), tr(M * A_vec))               # s t_a s^(-1) = t_(s(a))
    assert iso_eq(comp(s, tr(A_vec)), comp(tr(M * A_vec), s))                  # s t_a = t_(s(a)) s
    gg = comp(tr([b1, b2]), s)
    assert iso_eq(comp(gg, tr(A_vec), inverse(gg)), tr(M * A_vec))             # conjugate by t_b s
# the linear part of a product is the product of the linear parts: (A, a)(B, b) = (AB, Ab + a)
Bm = Matrix([[sp.Symbol("n11"), sp.Symbol("n12")], [sp.Symbol("n21"), sp.Symbol("n22")]])
P = comp(F, (Bm, Matrix([b1, b2])))
assert P[0] == F[0] * Bm and sp.expand(P[1] - (F[0] * Matrix([b1, b2]) + F[1])) == Z
done("grp.linear.translations-normal-in-euclidean-group")

# --- grp.linear.eg-rotation-about-another-point --------------------------------------------
C = Matrix([c1, c2])
rho = comp(tr(C), lin(Rot(theta)), tr(-C))
assert iso_eq(rho, (Rot(theta), C - Rot(theta) * C))
assert mat_eq(apply(rho, C), C)
assert is_zero((I2 - Rot(theta)).det() - (2 - 2 * cos(theta)))
half_turn_case = comp(tr(half), lin(Rot(pi / 2)), tr(-half))
assert half_turn_case == (Rot(pi / 2), Matrix([1, 0]))                         # the first opening case
done("grp.linear.eg-rotation-about-another-point")

# --- grp.linear.eg-reflection-in-a-line-off-the-origin --------------------------------------
c = Matrix([1, 0])
assert comp(tr(c), lin(Ref(pi / 2)), tr(-c)) == (Ref(pi / 2), Matrix([2, 0]))
assert c - Ref(pi / 2) * c == Matrix([2, 0])
# in general c - Ref(phi) c is twice the component of c along v = (-sin phi, cos phi)
v = Matrix([-sin(phi), cos(phi)])
assert mat_eq(C - Ref(phi) * C, 2 * (C.T * v)[0] * v)
done("grp.linear.eg-reflection-in-a-line-off-the-origin")

# --- grp.linear.eg-symmetries-of-the-square-in-o2 -------------------------------------------
corners = {(1, 1), (-1, 1), (-1, -1), (1, -1)}
eight = [Rot(k * pi / 2) for k in range(4)] + [Ref(k * pi / 4) for k in range(4)]
assert len({tuple(M) for M in eight}) == 8
for M in eight:
    assert {tuple(M * Matrix(cc)) for cc in corners} == corners
# every linear map carrying the corners to the corners has entries in {-1, 0, 1}; search them all
found = set()
for entries in itertools.product((-1, 0, 1), repeat=4):
    M = Matrix(2, 2, entries)
    if {tuple(M * Matrix(cc)) for cc in corners} == corners:
        found.add(tuple(M))
assert found == {tuple(M) for M in eight}
r, fl = Rot(pi / 2), Ref(0)
assert r ** 4 == I2 and r ** 2 != I2 and fl ** 2 == I2 and fl * r * fl == r.inv()
# the regular n-gon with vertices Rot(2 pi k / n) e_1 is carried to itself by Rot(2 pi k / n) and Ref(pi k / n)
for n in (3, 5, 6):
    verts = [Rot(2 * pi * k / n) * e1 for k in range(n)]
    key = lambda w: (sp.nsimplify(sp.simplify(w[0])), sp.nsimplify(sp.simplify(w[1])))
    vs = {key(w) for w in verts}
    for k in range(n):
        for M in (Rot(2 * pi * k / n), Ref(pi * k / n)):
            assert {key(M * w) for w in verts} == vs
done("grp.linear.eg-symmetries-of-the-square-in-o2")

# --- grp.linear.eg-glide-reflection ---------------------------------------------------------
u = Matrix([cos(phi), sin(phi)])
assert mat_eq(Ref(phi) * u, u) and mat_eq(Ref(phi) * v, -v)
beta, xi, eta = sp.symbols("beta xi eta", real=True)
rho_l = comp(tr(beta * v), lin(Ref(phi)), tr(-beta * v))                          # reflection in the line through beta v
assert iso_eq(rho_l, (Ref(phi), 2 * beta * v))                                   # = t_(2 beta v) Ref(phi)
w = lam * u
glide = comp(tr(w), rho_l)                                                       # g = t_w rho
assert iso_eq(glide, (Ref(phi), lam * u + 2 * beta * v))                         # = t_(lam u + 2 beta v) Ref(phi)
assert iso_eq(comp(rho_l, tr(w)), glide)                                         # rho t_w = t_w rho
# conversely t_(lam u + mu v) Ref(phi) is the glide with axis through (mu/2) v
assert iso_eq(comp(tr(w), comp(tr(mu / 2 * v), lin(Ref(phi)), tr(-mu / 2 * v))), (Ref(phi), lam * u + mu * v))
xx = xi * u + eta * v
assert mat_eq(apply(glide, xx), (xi + lam) * u + (2 * beta - eta) * v)
assert mat_eq(apply(glide, xx) - xx, lam * u + 2 * (beta - eta) * v)
on_l = xi * u + beta * v
assert mat_eq(apply(glide, on_l), on_l + w)                                      # the axis slides along itself by w
assert iso_eq(comp(glide, glide), tr(2 * w))                                     # g^2 = t_(2w)
g0 = comp(tr([1, 0]), lin(Ref(0)))
assert apply(g0, X) == Matrix([x1 + 1, -x2]) and comp(g0, g0) == tr([2, 0])
assert sp.solve(list(apply(g0, X) - X), [x1, x2], dict=True) == []
done("grp.linear.eg-glide-reflection")

# --- grp.linear.false-every-isometry-is-linear ----------------------------------------------
assert apply(tr([1, 0]), Z) == Matrix([1, 0])
done("grp.linear.false-every-isometry-is-linear")

# --- grp.linear.false-two-points-determine-an-isometry --------------------------------------
assert Ref(0) * Z == Z and Ref(0) * e1 == e1 and Ref(0) * (2 * e1) == 2 * e1 and Ref(0) * e2 == -e2
assert Ref(0) != I2
done("grp.linear.false-two-points-determine-an-isometry")

# --- grp.linear.false-product-of-reflections-is-a-reflection ---------------------------------
assert Ref(0) * Ref(pi / 4) == Rot(-pi / 2) == Matrix([[0, 1], [-1, 0]])
assert (Ref(0) * Ref(pi / 4)).det() == 1
done("grp.linear.false-product-of-reflections-is-a-reflection")

# --- grp.linear.false-euclidean-group-is-a-direct-product -------------------------------------
lhs, rhs = comp(lin(Rot(pi)), tr([1, 0])), comp(tr([1, 0]), lin(Rot(pi)))
assert lhs == comp(tr([-1, 0]), lin(Rot(pi))) and lhs != rhs
assert apply(lhs, Z) == Matrix([-1, 0]) and apply(rhs, Z) == Matrix([1, 0])
done("grp.linear.false-euclidean-group-is-a-direct-product")

# --- grp.linear.false-length-preserving-map-is-orthogonal --------------------------------------
fold = lambda w: w if w[1] >= 0 else Matrix([w[0], -w[1]])
assert fold(e2) == e2 and fold(-e2) == e2 and fold(Z) == Z
assert all(sq(fold(Matrix(w))) == sq(Matrix(w)) for w in [(1, 2), (3, -4), (-1, -1), (0, -5)])
done("grp.linear.false-length-preserving-map-is-orthogonal")

# --- x.grp.linear.plane-isometries.01 (find-flaw) -----------------------------------------------
assert Ref(0) * e2 == -e2 and (e2.T * e1)[0] == 0 and ((-e2).T * e1)[0] == 0
done("x.grp.linear.plane-isometries.01")

# --- x.grp.linear.plane-isometries.02 ------------------------------------------------------------
U_, W_ = Matrix([a1, a2]), Matrix([b1, b2])
assert sp.expand((U_.T * W_)[0] - (sq(U_) + sq(W_) - sq(U_ - W_)) / 2) == 0
for M in (Rot(theta), Ref(phi)):                     # for s in O_2 the three terms are unchanged
    assert is_zero(sq(M * X) - sq(X)) and is_zero(sq(M * X - M * Y) - sq(X - Y))
    assert is_zero(((M * X).T * (M * Y))[0] - (X.T * Y)[0])
done("x.grp.linear.plane-isometries.02")

# --- x.grp.linear.plane-isometries.03 ------------------------------------------------------------
assert mat_eq(Ref(phi) * Rot(theta), Ref(phi - theta / 2))
assert mat_eq(Rot(theta) * Ref(phi), Ref(phi + theta / 2))
assert Ref(pi / 2) * Rot(pi / 2) == Ref(pi / 4) and Rot(pi / 2) * Ref(pi / 2) == Ref(3 * pi / 4)
assert Ref(pi / 4) != Ref(3 * pi / 4)
assert mat_eq(Ref(pi / 3) * Ref(pi / 12), Rot(pi / 2))
done("x.grp.linear.plane-isometries.03")

# --- x.grp.linear.plane-isometries.04 ------------------------------------------------------------
assert mat_eq(Ref(theta + pi / 4) * Rot(theta), Ref(theta / 2 + pi / 4))
assert mat_eq(Rot(theta) * Ref(theta + pi / 4), Ref(3 * theta / 2 + pi / 4))
assert Rot(pi / 2) * Ref(3 * pi / 4) == Ref(0) and Ref(pi / 2) == Matrix([[-1, 0], [0, 1]]) != Ref(0)
done("x.grp.linear.plane-isometries.04")

# --- x.grp.linear.plane-isometries.05 ------------------------------------------------------------
for M in (Rot(theta), Ref(phi)):
    h = comp(tr(A_vec), lin(M), tr(-A_vec))
    assert mat_eq(apply(h, Z), A_vec - M * A_vec)
assert apply(comp(tr(A_vec), lin(Rot(pi)), tr(-A_vec)), Z) == 2 * A_vec
# g O_2 g^(-1) fixes g(0): for g = t_b s and r in O_2, (g r g^(-1))(g(0)) = g(0)
for M in (Rot(theta), Ref(phi)):
    for R in (Rot(alpha), Ref(alpha)):
        gg = comp(tr([b1, b2]), lin(M))
        assert mat_eq(apply(comp(gg, lin(R), inverse(gg)), apply(gg, Z)), apply(gg, Z))
done("x.grp.linear.plane-isometries.05")

# --- x.grp.linear.plane-isometries.06 ------------------------------------------------------------
for M in (Rot(theta), Ref(phi)):
    s = lin(M)
    assert iso_eq(comp(tr(A_vec), s), comp(s, tr(M.inv() * A_vec)))           # t_a s = s t_(s^(-1)(a))
    assert iso_eq(comp(s, tr(A_vec)), comp(tr(M * A_vec), s))                  # s t_a = t_(s(a)) s
assert comp(tr([1, 0]), lin(Rot(pi / 2))) == comp(lin(Rot(pi / 2)), tr([0, -1]))
done("x.grp.linear.plane-isometries.06")

# --- x.grp.linear.plane-isometries.08 ------------------------------------------------------------
assert mat_eq(Rot(alpha) * Rot(theta) * Rot(-alpha), Rot(theta))
assert mat_eq(Ref(p) * Rot(theta) * Ref(p), Rot(-theta))
assert mat_eq(Rot(alpha) * Ref(phi) * Rot(-alpha), Ref(phi + alpha))
assert mat_eq(Ref(p) * Ref(phi) * Ref(p), Ref(2 * p - phi))
# in D_4 the four reflections fall into the two classes {Ref(0), Ref(pi/2)} and {Ref(pi/4), Ref(3 pi/4)}
d4 = [Rot(k * pi / 2) for k in range(4)] + [Ref(k * pi / 4) for k in range(4)]
key8 = lambda M: tuple(M)
cls = lambda M: frozenset(key8(h * M * h.inv()) for h in d4)
assert cls(Ref(0)) == frozenset({key8(Ref(0)), key8(Ref(pi / 2))})
assert cls(Ref(pi / 4)) == frozenset({key8(Ref(pi / 4)), key8(Ref(3 * pi / 4))})
for k in range(4):
    for j in range(8):
        for ph in (0, pi / 4, pi / 2, 3 * pi / 4):
            assert Rot(k * pi / 2) * Ref(ph) * Rot(-k * pi / 2) == Ref(ph + k * pi / 2)
            assert Ref(j * pi / 4) * Ref(ph) * Ref(j * pi / 4) == Ref(j * pi / 2 - ph)
done("x.grp.linear.plane-isometries.08")

# --- x.grp.linear.plane-isometries.09 ------------------------------------------------------------
assert Rot(pi) == -I2
assert mat_eq(Ref(0) * Rot(theta) * Ref(0), Rot(-theta))
assert Rot(pi / 2) * Ref(phi) - Ref(phi) * Rot(pi / 2) != sp.zeros(2)
assert mat_eq(Rot(pi / 2) * Ref(phi), Ref(phi + pi / 4)) and mat_eq(Ref(phi) * Rot(pi / 2), Ref(phi - pi / 4))
assert is_zero((Rot(pi / 2) * Ref(phi) - Ref(phi) * Rot(pi / 2))[0, 0] + 2 * sin(2 * phi))
assert is_zero((Rot(pi / 2) * Ref(phi) - Ref(phi) * Rot(pi / 2))[0, 1] - 2 * cos(2 * phi))
assert iso_eq(comp(lin(Rot(pi)), tr(A_vec), lin(Rot(pi))), tr(-A_vec))
done("x.grp.linear.plane-isometries.09")

# --- x.grp.linear.plane-isometries.10 ------------------------------------------------------------
h = comp(lin(Rot(pi / 2)), (Ref(pi / 2), Matrix([2, 0])))
assert h == (Ref(3 * pi / 4), Matrix([0, 2])) and Ref(3 * pi / 4) == Matrix([[0, -1], [-1, 0]])
assert apply(h, X) == Matrix([-x2, 2 - x1])
assert sp.solve(list(apply(h, X) - X), [x1, x2], dict=True) == []
u34 = Matrix([cos(3 * pi / 4), sin(3 * pi / 4)])
assert sp.simplify((Matrix([0, 2]).T * u34)[0] - sqrt(2)) == 0
v34 = Matrix([-sin(3 * pi / 4), cos(3 * pi / 4)])
assert sp.simplify(u34 - Matrix([-1, 1]) / sqrt(2)) == Z and sp.simplify(v34 - Matrix([-1, -1]) / sqrt(2)) == Z
mu34 = sp.simplify((Matrix([0, 2]).T * v34)[0])
assert mu34 == -sqrt(2)
assert sp.simplify(sqrt(2) * u34 + mu34 * v34 - Matrix([0, 2])) == Z
assert sp.simplify(mu34 / 2 * v34 - half) == Z and sp.simplify(sqrt(2) * u34 - Matrix([-1, 1])) == Z
assert sum(half) == 1                                                           # (1/2, 1/2) lies on x1 + x2 = 1
assert comp(h, h) == tr([-2, 2]) and sp.simplify(Matrix([-2, 2]) - 2 * sqrt(2) * u34) == Z
# the axis x1 + x2 = 1 is carried to itself, each point moved by (-1, 1)
on_axis = Matrix([x1, 1 - x1])
assert sp.expand(apply(h, on_axis) - on_axis) == Matrix([-1, 1]) and sp.expand(sum(apply(h, on_axis)) - 1) == 0
# "Where else": the reflection in the x1-axis and the rotation through theta about C = (c1, c2), in either
# order, give t_a Ref(-+ theta/2) whose a has component 2 c2 sin(theta/2) along the mirror direction;
# this is non-zero (a glide reflection) exactly when C is off the mirror and theta is not a multiple of 2 pi
rot_C = comp(tr(C), lin(Rot(theta)), tr(-C))
for sgn, gg in ((-1, comp(lin(Ref(0)), rot_C)), (1, comp(rot_C, lin(Ref(0))))):
    assert mat_eq(gg[0], Ref(sgn * theta / 2))
    u_s = Matrix([cos(sgn * theta / 2), sin(sgn * theta / 2)])
    assert is_zero((gg[1].T * u_s)[0] - 2 * c2 * sin(theta / 2))
done("x.grp.linear.plane-isometries.10")

# --- x.grp.linear.plane-isometries.11 ------------------------------------------------------------
r_half = (Ref(pi / 2), Matrix([1, 0]))                                         # reflection in x = 1/2
assert apply(r_half, Matrix([Rational(1, 2), y1])) == Matrix([Rational(1, 2), y1])
assert comp(r_half, lin(Ref(pi / 2))) == tr([1, 0])
assert comp(lin(Ref(pi / 2)), r_half) == tr([-1, 0])                           # the other order
assert 2 * Matrix([Rational(1, 2), 0]) == Matrix([1, 0])                       # twice the vector from m to l
assert mat_eq(Ref(p) * Ref(q), Rot(2 * (p - q)))
done("x.grp.linear.plane-isometries.11")

# --- x.grp.linear.plane-isometries.12 ------------------------------------------------------------
assert Rot(pi) ** 2 == I2 and Rot(pi) != I2 and Rot(pi).det() == 1
for M in (Rot(theta), Ref(phi)):
    assert (comp(tr(A_vec), lin(M)))[0] == M
# rotation through theta about c, then through -theta about d: a translation by (I - Rot(-theta))(d - c)
D = Matrix([b1, b2])
rc = comp(tr(C), lin(Rot(theta)), tr(-C))
rd = comp(tr(D), lin(Rot(-theta)), tr(-D))
prod = comp(rd, rc)
assert mat_eq(prod[0], I2) and mat_eq(prod[1], (I2 - Rot(-theta)) * (D - C))
inst = comp(comp(tr(e1), lin(Rot(pi)), tr(-e1)), lin(Rot(pi)))
assert inst == tr([2, 0])
done("x.grp.linear.plane-isometries.12")

# --- x.grp.linear.plane-isometries.13 ------------------------------------------------------------
rr = lambda x: -x
ss = lambda x: 1 - x
xs = sp.Symbol("x", real=True)
assert sp.expand(ss(rr(xs)) - (xs + 1)) == 0 and sp.expand(rr(ss(xs)) - (xs - 1)) == 0
assert rr(rr(xs)) == xs and sp.expand(ss(ss(xs))) == xs
# x -> 1 + x has infinite order: its n-th power is x -> x + n
assert all(sp.expand(sp.Lambda(xs, xs + n)(xs) - xs) != 0 for n in range(1, 50))
# the case analysis: if g(x) = -x with x != 0 then |g(x) - 1| = |x + 1| differs from |x - 1|
assert sp.solve(sp.Eq((xs + 1) ** 2, (xs - 1) ** 2), xs) == [0]
done("x.grp.linear.plane-isometries.13")

# --- x.grp.linear.plane-isometries.14 ------------------------------------------------------------
# t_a Rot(theta), theta not a multiple of 2 pi: the unique fixed point is (I - Rot(theta))^(-1) a
fixed = (I2 - Rot(theta)).inv() * A_vec
assert mat_eq(apply(comp(tr(A_vec), lin(Rot(theta))), fixed), fixed)
assert iso_eq(comp(tr(fixed), lin(Rot(theta)), tr(-fixed)), comp(tr(A_vec), lin(Rot(theta))))
# t_a Ref(phi) with a = lam u + mu v: x = al u + be v is fixed exactly when lam = 0 and be = mu/2
al, be = sp.symbols("al be", real=True)
xx = al * u + be * v
fr = comp(tr(lam * u + mu * v), lin(Ref(phi)))
assert mat_eq(apply(fr, xx) - xx, lam * u + (mu - 2 * be) * v)
assert mat_eq(fr[0], Ref(phi))
# when lam = 0 it is the reflection in the line through (mu/2) v in the direction u
fr0 = comp(tr(mu * v), lin(Ref(phi)))
assert iso_eq(comp(tr(mu / 2 * v), lin(Ref(phi)), tr(-mu / 2 * v)), fr0)
done("x.grp.linear.plane-isometries.14")

# --- x.grp.linear.plane-isometries.15 ------------------------------------------------------------
Pv = Matrix([a1, a2])
refl_bis = lambda w: w - 2 * (((w.T * Pv)[0] - sq(Pv) / 2) / sq(Pv)) * Pv   # mirror: the points equidistant from 0 and p
assert sp.simplify(refl_bis(Z) - Pv) == Z and sp.simplify(refl_bis(Pv)) == Z
assert sp.simplify(refl_bis(refl_bis(X)) - X) == Z
assert sp.simplify(sq(refl_bis(X) - refl_bis(Y)) - sq(X - Y)) == 0
assert mat_eq(Rot(theta), Ref(theta / 2) * Ref(0))
done("x.grp.linear.plane-isometries.15")

# --- x.grp.linear.plane-isometries.16 ------------------------------------------------------------
# a rotation of order 3 about a point: the centroid of the orbit of 0 is fixed
f3 = comp(tr([3, 1]), lin(Rot(2 * pi / 3)))
orbit = [Z, apply(f3, Z), apply(comp(f3, f3), Z)]
assert sp.simplify(apply(comp(f3, f3, f3), Z)) == Z and iso_eq(comp(f3, f3, f3), (I2, Z))
cen = sp.simplify((orbit[0] + orbit[1] + orbit[2]) / 3)
assert sp.simplify(apply(f3, cen) - cen) == Z
# an affine map carries the average of points to the average of their images
pts = [Matrix([x1, x2]), Matrix([y1, y2]), Matrix([b1, b2])]
avg = (pts[0] + pts[1] + pts[2]) / 3
assert sp.expand(apply(F, avg) - (apply(F, pts[0]) + apply(F, pts[1]) + apply(F, pts[2])) / 3) == Z
# a non-zero translation and a glide reflection have infinite order: their n-th powers move 0
for n in range(1, 30):
    pw = (I2, Z)
    for _ in range(n):
        pw = comp(g0, pw)
    assert apply(pw, Z) != Z
# only the even powers of a glide reflection are translations; the odd ones have linear part Ref(phi)
assert iso_eq(comp(glide, glide, glide), (Ref(phi), 3 * lam * u + 2 * beta * v))
# a rotation through 2 pi k / n about c has n-th power the identity (n = 5, k = 2)
rc5 = comp(tr(C), lin(Rot(2 * pi * 2 / 5)), tr(-C))
pw = (I2, Z)
for _ in range(5):
    pw = comp(rc5, pw)
assert iso_eq(pw, (I2, Z))
# two half-turns about 0 and about e_1 compose to a translation by 2 e_1
assert comp(comp(tr(e1), lin(Rot(pi)), tr(-e1)), lin(Rot(pi))) == tr([2, 0])
done("x.grp.linear.plane-isometries.16")
