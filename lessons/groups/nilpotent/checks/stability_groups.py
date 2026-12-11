"""Checks of the concrete claims in 08-stability-groups.md.

Run from the cluster directory: python3 checks/stability_groups.py
Plain Python; no package is needed. Every group is built as a finite set of hashable elements with a
multiplication, and automorphisms are found by trying all images of a generating set.
Composition of maps is right to left, as in the lesson: (a b)(x) = a(b(x)).
"""
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# --- a small toolkit ------------------------------------------------------------------------------

class Group:
    """A finite group given by generators and a multiplication function on hashable elements."""

    def __init__(self, gens, mul, e, name=""):
        self.mul_raw, self.name = mul, name
        elems, seen, frontier = [e], {e}, [e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = mul(g, x)
                    if y not in seen:
                        seen.add(y)
                        elems.append(y)
                        new.append(y)
            frontier = new
        self.el = elems
        self.n = len(elems)
        self.ix = {x: i for i, x in enumerate(elems)}
        self.e = 0
        self.T = [[self.ix[mul(a, b)] for b in elems] for a in elems]
        self.inv = [next(j for j in range(self.n) if self.T[i][j] == 0) for i in range(self.n)]
        self.gens = [self.ix[g] for g in gens]

    def m(self, *xs):
        out = 0
        for x in xs:
            out = self.T[out][x]
        return out

    def i(self, x):
        return self.ix[x]

    def order(self, x):
        k, y = 1, x
        while y != 0:
            y, k = self.T[y][x], k + 1
        return k

    def comm(self, x, y):
        """[x, y] = x^-1 y^-1 x y."""
        return self.m(self.inv[x], self.inv[y], x, y)

    def generated(self, xs):
        S, frontier = {0}, [0]
        while frontier:
            new = []
            for a in frontier:
                for x in xs:
                    b = self.T[x][a]
                    if b not in S:
                        S.add(b)
                        new.append(b)
            frontier = new
        return frozenset(S)

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.T[z][g] == self.T[g][z] for g in range(self.n)))

    def derived(self):
        return self.generated([self.comm(x, y) for x in range(self.n) for y in range(self.n)])

    def automorphisms(self, gens=None):
        """All automorphisms, as tuples a with a[x] the image of x; found from the images of `gens`."""
        gens = self.gens if gens is None else gens
        assert self.generated(gens) == frozenset(range(self.n))
        orders = [self.order(g) for g in gens]
        cands = [[y for y in range(self.n) if self.order(y) == o] for o in orders]
        out = []
        for imgs in product(*cands):
            phi = {0: 0}
            frontier, ok = [0], True
            while frontier and ok:
                new = []
                for x in frontier:
                    for g, h in zip(gens, imgs):
                        y, v = self.T[g][x], self.T[h][phi[x]]
                        if y in phi:
                            if phi[y] != v:
                                ok = False
                                break
                        else:
                            phi[y] = v
                            new.append(y)
                    if not ok:
                        break
                frontier = new
            if ok and len(set(phi.values())) == self.n:
                out.append(tuple(phi[x] for x in range(self.n)))
        return out


def homs(G, H, target=None):
    """All homomorphisms G -> H with image in `target` (a subgroup of H), found from generator images."""
    target = range(H.n) if target is None else target
    out = []
    for imgs in product(sorted(target), repeat=len(G.gens)):
        f = {0: 0}
        frontier, ok = [0], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, h in zip(G.gens, imgs):
                    y, v = G.T[g][x], H.T[h][f[x]]
                    if y in f:
                        ok = ok and f[y] == v
                    else:
                        f[y] = v
                        new.append(y)
            frontier = new
        if ok:
            out.append(tuple(f[x] for x in range(G.n)))
    return out


def compose(a, b):
    """(a b)(x) = a(b(x))."""
    return tuple(a[b[x]] for x in range(len(a)))


def inverse_map(a):
    out = [0] * len(a)
    for x, y in enumerate(a):
        out[y] = x
    return tuple(out)


def identity(n):
    return tuple(range(n))


def stability_group(G, auts, chain):
    """Automorphisms a with x^-1 a(x) in chain[i+1] for every x in chain[i]."""
    out = []
    for a in auts:
        if all(G.m(G.inv[x], a[x]) in chain[k + 1] for k in range(len(chain) - 1) for x in chain[k]):
            out.append(a)
    return out


def map_group_class(G, maps):
    """Nilpotency class of a group of maps (tuples) under composition; None if not nilpotent."""
    maps = list(set(maps))
    n = len(maps[0])
    idm = identity(n)

    def comm(a, b):
        return compose(compose(inverse_map(a), inverse_map(b)), compose(a, b))

    def gen(xs):
        S, frontier = {idm}, [idm]
        while frontier:
            new = []
            for a in frontier:
                for x in xs:
                    b = compose(x, a)
                    if b not in S:
                        S.add(b)
                        new.append(b)
            frontier = new
        return S

    term, c = set(maps), 0
    while len(term) > 1:
        nxt = gen([comm(a, b) for a in term for b in maps])
        if nxt == term:
            return None
        term, c = nxt, c + 1
    return c


def is_abelian_maps(maps):
    return all(compose(a, b) == compose(b, a) for a in maps for b in maps)


def map_order(a):
    k, b = 1, a
    while b != identity(len(a)):
        b, k = compose(a, b), k + 1
    return k


def inner(G, g):
    return tuple(G.m(g, x, G.inv[g]) for x in range(G.n))


def perm_mul(p, q):
    """Permutations as tuples, composed right to left."""
    return tuple(p[q[i]] for i in range(len(q)))


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for k in range(len(c)):
            p[c[k]] = c[(k + 1) % len(c)]
    return tuple(p)


def mat_mul(p):
    def mul(A, B):
        k = int(round(len(A) ** 0.5))
        return tuple(sum(A[r * k + t] * B[t * k + c] for t in range(k)) % p for r in range(k) for c in range(k))
    return mul


def abelian(*mods):
    gens = []
    for k in range(len(mods)):
        gens.append(tuple(1 if t == k else 0 for t in range(len(mods))))
    mul = lambda a, b: tuple((x + y) % m for x, y, m in zip(a, b, mods))
    return Group(gens, mul, tuple(0 for _ in mods))


def semidirect_cyclic(n, m, r):
    """C_n x| C_m with the generator of C_m acting by x -> x^r; elements (i, j) meaning x^i y^j."""
    def mul(a, b):
        return ((a[0] + pow(r, a[1], n) * b[0]) % n, (a[1] + b[1]) % m)
    return Group([(1, 0), (0, 1)], mul, (0, 0))


def dihedral(k):
    """D_k of order 2k as permutations of the k corners: r a rotation, s a reflection."""
    r = cyc(k, list(range(k)))
    s = tuple((-i) % k for i in range(k))
    return Group([r, s], perm_mul, tuple(range(k))), r, s


def frattini(G):
    """Intersection of the maximal subgroups (G small)."""
    subs = set()
    for x in range(G.n):
        for y in range(G.n):
            subs.add(G.generated([x, y]))
    subs.discard(frozenset(range(G.n)))
    maximal = [H for H in subs if not any(H < K for K in subs)]
    out = frozenset(range(G.n))
    for H in maximal:
        out &= H
    return out


def gl_order(d, p):
    out = 1
    for k in range(d):
        out *= p ** d - p ** k
    return out


# --- standard groups -----------------------------------------------------------------------------

D4, r4, s4 = dihedral(4)
R, S = D4.i(r4), D4.i(s4)
R2 = D4.m(R, R)
Z_D4 = D4.centre()
assert Z_D4 == {0, R2}
AUT_D4 = D4.automorphisms()
assert len(AUT_D4) == 8

# Q_8 inside GL_2(F_3): i = [[0,1],[-1,0]], j = [[1,1],[1,-1]]
mul3 = mat_mul(3)
qi, qj = (0, 1, 2, 0), (1, 1, 1, 2)
Q8 = Group([qi, qj], mul3, (1, 0, 0, 1))
assert Q8.n == 8
I, J = Q8.i(qi), Q8.i(qj)
K = Q8.m(I, J)
MINUS = Q8.m(I, I)
assert Q8.m(J, J) == MINUS and Q8.m(K, K) == MINUS and Q8.m(J, I) == Q8.m(MINUS, K)
Z_Q8 = Q8.centre()
assert Z_Q8 == {0, MINUS}
AUT_Q8 = Q8.automorphisms()
assert len(AUT_Q8) == 24


# --- grp.nilpotent.pair-unitriangular-and-inner-d4 ----------------------------------------------
for p in (2, 3):
    vecs = list(product(range(p), repeat=3))
    # all invertible 3 x 3 matrices, as maps of column vectors; matrix entries m[r][c] = m[3r + c]
    def apply(m, v):
        return tuple(sum(m[3 * r + c] * v[c] for c in range(3)) % p for r in range(3))
    span1 = {(t, 0, 0) for t in range(p)}
    span12 = {(t, u, 0) for t in range(p) for u in range(p)}
    full = set(vecs)
    chain = [full, span12, span1, {(0, 0, 0)}]
    stab = []
    for m in product(range(p), repeat=9):
        images = {apply(m, v) for v in vecs}
        if len(images) != p ** 3:
            continue
        if all(tuple((a - b) % p for a, b in zip(apply(m, v), v)) in chain[k + 1]
               for k in range(3) for v in chain[k]):
            stab.append(m)
    upper_unitriangular = [m for m in product(range(p), repeat=9)
                           if m[0] == m[4] == m[8] == 1 and m[3] == m[6] == m[7] == 0]
    assert sorted(stab) == sorted(upper_unitriangular) and len(stab) == p ** 3
    U = Group(stab, mat_mul(p), (1, 0, 0, 0, 1, 0, 0, 0, 1))
    assert U.n == p ** 3 and len(U.centre()) == p and U.derived() == U.centre()  # class exactly 2
# Case 2: the automorphisms of D_4 trivial on D_4/Z and on Z are the four inner automorphisms
stab_d4_z = stability_group(D4, AUT_D4, [frozenset(range(8)), Z_D4, frozenset([0])])
inn_d4 = {inner(D4, g) for g in range(8)}
assert set(stab_d4_z) == inn_d4 and len(inn_d4) == 4 and is_abelian_maps(stab_d4_z)
assert all(map_order(a) <= 2 for a in stab_d4_z)
# the four images (r, s) -> (r^{+-1}, s or r^2 s)
assert {(a[R], a[S]) for a in stab_d4_z} == {(x, y) for x in (R, D4.inv[R]) for y in (S, D4.m(R2, S))}
done("grp.nilpotent.pair-unitriangular-and-inner-d4")

# --- grp.nilpotent.eg-stability-group-of-a-flag (p = 2, n = 4; and p = 3, n = 3 above) --------------
p, n = 2, 4
vecs = list(product(range(p), repeat=n))
def apply4(m, v):
    return tuple(sum(m[n * r + c] * v[c] for c in range(n)) % p for r in range(n))
flag = [set(v for v in vecs if all(v[t] == 0 for t in range(k, n))) for k in range(n, -1, -1)]
count = 0
for m in product(range(p), repeat=n * n):
    if len({apply4(m, v) for v in vecs}) != p ** n:
        continue
    if all(tuple((a - b) % p for a, b in zip(apply4(m, v), v)) in flag[k + 1] for k in range(n) for v in flag[k]):
        assert all(m[n * r + r] == 1 for r in range(n)) and all(m[n * r + c] == 0 for r in range(n) for c in range(r))
        count += 1
assert count == p ** (n * (n - 1) // 2) == 64
done("grp.nilpotent.eg-stability-group-of-a-flag (instances p = 2, 3 with n = 3 and p = 2 with n = 4)")

# --- grp.nilpotent.stability-group-of-two-steps: crossed homomorphisms ----------------------------

def crossed_homs(G, N):
    """Crossed homomorphisms d: G/N -> Z(N), d(xy) = d(x) . x d(y) x^-1, as dicts on coset reps."""
    ZN = [z for z in N if all(G.T[z][m] == G.T[m][z] for m in N)]
    cosets, rep = [], {}
    for g in range(G.n):
        if g not in rep:
            c = frozenset(G.m(g, x) for x in N)
            cosets.append(g)
            for y in c:
                rep[y] = g
    out = []
    for vals in product(ZN, repeat=len(cosets)):
        d = dict(zip(cosets, vals))
        if all(d[rep[G.m(x, y)]] == G.m(d[x], x, d[y], G.inv[x]) for x in cosets for y in cosets):
            out.append(d)
    return out, rep


def check_two_steps(G, N, auts):
    N = frozenset(N)
    stab = stability_group(G, auts, [frozenset(range(G.n)), N, frozenset([0])])
    Z1, rep = crossed_homs(G, N)
    assert len(stab) == len(Z1)
    # a -> d_a with d_a(gN) = a(g) g^-1 is a bijection onto Z^1 and turns composition into pointwise product
    def d_of(a):
        return {g: G.m(a[g], G.inv[g]) for g in set(rep.values())}
    ds = [d_of(a) for a in stab]
    for a in stab:
        for g in range(G.n):
            assert G.m(a[g], G.inv[g]) == d_of(a)[rep[g]]  # depends only on the coset
    assert sorted(sorted(d.items()) for d in ds) == sorted(sorted(d.items()) for d in Z1)
    for a in stab:
        for b in stab:
            da, db, dab = d_of(a), d_of(b), d_of(compose(a, b))
            assert all(dab[g] == G.m(da[g], db[g]) for g in dab)
    return stab


# D_4 > Z > 1: four, = Hom(V_4, C_2)
assert len(check_two_steps(D4, Z_D4, AUT_D4)) == 4
# D_4 > <r> > 1: four, cyclic of order 4, generated by s -> r s
RN = D4.generated([R])
st = check_two_steps(D4, RN, AUT_D4)
assert len(st) == 4 and all(a[R] == R for a in st)
assert {a[S] for a in st} == {D4.m(x, S) for x in RN}
alpha1 = next(a for a in st if a[S] == D4.m(R, S))
assert map_order(alpha1) == 4
# S_3 > A_3 > 1: three (the inner automorphisms by A_3); Hom(C_2, C_3) is trivial
S3 = Group([cyc(3, [0, 1, 2]), cyc(3, [0, 1])], perm_mul, (0, 1, 2))
AUT_S3 = S3.automorphisms()
A3 = S3.generated([S3.i(cyc(3, [0, 1, 2]))])
st = check_two_steps(S3, A3, AUT_S3)
assert len(st) == 3 and set(st) == {inner(S3, g) for g in A3}
# A_4 > V_4 > 1: four (the inner automorphisms by V_4)
A4 = Group([cyc(4, [0, 1, 2]), cyc(4, [1, 2, 3])], perm_mul, (0, 1, 2, 3))
assert A4.n == 12
V4 = A4.derived()
assert len(V4) == 4
AUT_A4 = A4.automorphisms()
assert len(AUT_A4) == 24
st = check_two_steps(A4, V4, AUT_A4)
assert len(st) == 4 and set(st) == {inner(A4, g) for g in V4}
# Q_8 > Z > 1: four, = Hom(V_4, C_2) = Inn(Q_8)
st = check_two_steps(Q8, Z_Q8, AUT_Q8)
assert len(st) == 4 and set(st) == {inner(Q8, g) for g in range(8)}
# grp.nilpotent.eg-two-step-stability-groups, D_4 > Z: D_4/Z has order 4 and exponent 2, so it is V_4; Hom(V_4, C_2) has 4 elements
assert len(set(frozenset(D4.m(g, z) for z in Z_D4) for g in range(8))) == 4 and all(D4.m(g, g) in Z_D4 for g in range(8))
assert len(homs(abelian(2, 2), abelian(2))) == 4
# grp.nilpotent.eg-two-step-stability-groups, A_4 > V_4: A_4/V_4 = C_3 permutes the three involutions of V_4 in a 3-cycle
g3 = A4.i(cyc(4, [0, 1, 2]))
invols = [v for v in V4 if v != 0]
conj3 = {v: A4.m(g3, v, A4.inv[g3]) for v in invols}
assert set(conj3.values()) == set(invols) and all(conj3[v] != v for v in invols)
# of the 4^3 = 64 maps A_4/V_4 -> V_4, exactly 4 are crossed homomorphisms, the maps gV_4 -> v g v^-1 g^-1
Zc, rep_a4 = crossed_homs(A4, V4)
reps_a4 = sorted(set(rep_a4.values()))
assert len(reps_a4) == 3 and len(V4) ** len(reps_a4) == 64 and len(Zc) == 4
assert sorted(sorted(d.items()) for d in Zc) == sorted(
    sorted({g: A4.m(v, g, A4.inv[v], A4.inv[g]) for g in reps_a4}.items()) for v in V4)
# Hom(C_3, V_4) is trivial
assert len(homs(abelian(3), A4, V4)) == 1
# grp.nilpotent.false-two-steps-are-homomorphisms: Hom(C_2, C_3) is trivial, while the stability group has order 3
assert len(homs(abelian(2), abelian(3))) == 1
done("grp.nilpotent.stability-group-of-two-steps (instances D_4 > Z, D_4 > <r>, S_3 > A_3, A_4 > V_4, Q_8 > Z only)")
done("grp.nilpotent.eg-two-step-stability-groups")
done("grp.nilpotent.false-two-steps-are-homomorphisms")

# --- grp.nilpotent.stability-group-coprime.proof-fixed-points-in-each-coset (comparison paragraph) ----------
# in F_3^4 with the complete flag, a = 1 + N, N e_j = e_{j-1}: a^2(e_4) = e_4 + 2 e_3 + e_2, not e_4 + 2 e_3
def a_shift(v):
    return tuple((v[t] + (v[t + 1] if t < 3 else 0)) % 3 for t in range(4))
e4 = (0, 0, 0, 1)
z_ = tuple((u - w) % 3 for u, w in zip(a_shift(e4), e4))
assert z_ == (0, 0, 1, 0) and a_shift(a_shift(e4)) == (0, 1, 2, 1)
assert a_shift(a_shift(e4)) != tuple((u + 2 * w) % 3 for u, w in zip(e4, z_))
flag4 = [set(v for v in product(range(3), repeat=4) if all(v[t] == 0 for t in range(4 - k, 4))) for k in range(5)]
assert all(tuple((u - w) % 3 for u, w in zip(a_shift(v), v)) in flag4[k + 1] for k in range(4) for v in flag4[k])
done("grp.nilpotent.stability-group-coprime.proof-fixed-points-in-each-coset (the instance in the comparison only)")

# --- grp.nilpotent.central-automorphisms: instances -------------------------------------------------

def central_auts(G, auts):
    Z = G.centre()
    return [a for a in auts if all(G.m(G.inv[g], a[g]) in Z for g in range(G.n))]


def check_central(G, auts):
    Z = G.centre()
    inn = {inner(G, g) for g in range(G.n)}
    cent = central_auts(G, auts)
    commuting = [a for a in auts if all(compose(a, c) == compose(c, a) for c in inn)]
    assert set(cent) == set(commuting)
    # g -> g^-1 a(g) is a homomorphism into Z(G); a -> f_a is injective
    fs = set()
    for a in cent:
        f = tuple(G.m(G.inv[g], a[g]) for g in range(G.n))
        assert all(f[G.m(g, h)] == G.m(f[g], f[h]) for g in range(G.n) for h in range(G.n))
        fs.add(f)
    assert len(fs) == len(cent)
    # the image: homomorphisms f: G -> Z(G) with f(z) != z^-1 for every z in Z(G) other than e
    homs = []
    for imgs in product(sorted(Z), repeat=len(G.gens)):
        f = {0: 0}
        frontier, ok = [0], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, h in zip(G.gens, imgs):
                    y, v = G.T[g][x], G.T[h][f[x]]
                    if y in f:
                        ok = ok and f[y] == v
                    else:
                        f[y] = v
                        new.append(y)
            frontier = new
        if ok:
            homs.append(tuple(f[x] for x in range(G.n)))
    good = {f for f in homs if all(f[z] != G.inv[z] for z in Z if z != 0)}
    assert good == fs
    return cent, homs, inn


cent, homs, inn = check_central(Q8, AUT_Q8)
assert len(cent) == 4 and set(cent) == inn and len(homs) == 4
cent, homs, inn = check_central(D4, AUT_D4)
assert len(cent) == 4 and set(cent) == inn and len(homs) == 4
for p in (2, 3):
    Cp2 = abelian(p, p)
    auts = Cp2.automorphisms()
    cent, homs, inn = check_central(Cp2, auts)
    assert len(cent) == len(auts) == gl_order(2, p) and len(homs) == p ** 4
cent, homs, inn = check_central(S3, AUT_S3)
assert cent == [identity(6)] and len(AUT_S3) == 6 and set(AUT_S3) == inn
# grp.nilpotent.eg-central-automorphisms-of-small-groups: for D_4 and Q_8, G' = Z(G) of order 2 and G/G' has exponent 2
for G0_, Z0_ in ((D4, Z_D4), (Q8, Z_Q8)):
    assert G0_.derived() == Z0_ and len(Z0_) == 2 and all(G0_.m(g, g) in Z0_ for g in range(8))
done("grp.nilpotent.central-automorphisms (instances Q_8, D_4, C_2 x C_2, C_3 x C_3, S_3 only)")
done("grp.nilpotent.eg-central-automorphisms-of-small-groups")

# --- grp.nilpotent.false-central-automorphisms-homomorphic-to-hom: C_3 -------------------------------
C3 = abelian(3)
inv3 = next(a for a in C3.automorphisms() if a != identity(3))
f = tuple(C3.m(C3.inv[g], inv3[g]) for g in range(3))
# f(g) = g^-1 g^-1 = g in additive notation -2g = g mod 3: f is the identity map, of order 3 in Hom(C_3, C_3)
assert f == identity(3) and map_order(inv3) == 2
done("grp.nilpotent.false-central-automorphisms-homomorphic-to-hom")

# --- grp.nilpotent.eg-q8-on-its-frattini-quotient; grp.nilpotent.false-trivial-on-centre-coprime ------
tau = next(a for a in AUT_Q8 if a[I] == J and a[J] == K)
assert map_order(tau) == 3 and tau[K] == I
assert tau[MINUS] == MINUS  # fixes the centre elementwise
PHI_Q8 = frattini(Q8)
assert PHI_Q8 == Z_Q8
cosets_q8 = {frozenset(Q8.m(g, z) for z in PHI_Q8) for g in range(8)}
assert len(cosets_q8) == 4
moved = [c for c in cosets_q8 if frozenset(tau[g] for g in c) != c]
assert len(moved) == 3  # tau permutes the three non-trivial cosets in a 3-cycle
# kernel of Aut(Q_8) -> Aut(Q_8 / Phi) is Inn(Q_8), of order 4; the image is all of GL_2(F_2), of order 6
ker = [a for a in AUT_Q8 if all(frozenset(a[g] for g in c) == c for c in cosets_q8)]
assert set(ker) == {inner(Q8, g) for g in range(8)} and len(ker) == 4 and len(AUT_Q8) // len(ker) == 6
swap = next(a for a in AUT_Q8 if a[I] == J and a[J] == I)
moved = [c for c in cosets_q8 if frozenset(swap[g] for g in c) != c]
assert len(moved) == 2  # the swap of i and j acts on the three non-trivial cosets as a transposition
done("grp.nilpotent.eg-q8-on-its-frattini-quotient")
done("grp.nilpotent.false-trivial-on-centre-coprime")

# --- grp.nilpotent.eg-aut-of-c2-x-c4 -------------------------------------------------------------------
C4C2 = abelian(4, 2)
AUT = C4C2.automorphisms()
assert len(AUT) == 8
G0 = frozenset(range(8))
Omega1 = frozenset(x for x in range(8) if C4C2.m(x, x) == 0)
Phi = frattini(C4C2)
assert len(Omega1) == 4 and len(Phi) == 2 and Phi < Omega1
assert Phi == frozenset(C4C2.m(x, x) for x in range(8))
chain = [G0, Omega1, Phi, frozenset([0])]
assert all(frozenset(a[x] for x in H) == H for a in AUT for H in chain)
assert len(stability_group(C4C2, AUT, chain)) == 8
assert map_group_class(C4C2, AUT) == 2 and not is_abelian_maps(AUT)
xa, ya = C4C2.i((1, 0)), C4C2.i((0, 1))
a_ = next(al for al in AUT if al[xa] == C4C2.m(xa, ya) and al[ya] == ya)
b_ = next(al for al in AUT if al[xa] == xa and al[ya] == C4C2.m(ya, xa, xa))
assert compose(a_, b_)[xa] == C4C2.i((1, 1)) and compose(b_, a_)[xa] == C4C2.i((3, 1))
order4 = [g for g in range(8) if C4C2.order(g) == 4]
assert len(order4) == 4 and {al[xa] for al in AUT} == set(order4)
for g in order4:
    outside = [h for h in range(8) if C4C2.order(h) == 2 and h not in C4C2.generated([g])]
    assert len(outside) == 2 and {al[ya] for al in AUT if al[xa] == g} == set(outside)
done("grp.nilpotent.eg-aut-of-c2-x-c4")

# --- grp.nilpotent.false-trivial-on-n-and-quotient-is-trivial -------------------------------------------
C4 = abelian(4)
inv4 = tuple(C4.inv[x] for x in range(4))
N2 = frozenset([0, C4.i((2,))])
assert inv4 in stability_group(C4, C4.automorphisms(), [frozenset(range(4)), N2, frozenset([0])])
assert inv4 != identity(4)
V = abelian(2, 2)
shear = tuple(V.i(((v[0] + v[1]) % 2, v[1])) for v in V.el)
N = frozenset([0, V.i((1, 0))])
assert shear in stability_group(V, V.automorphisms(), [frozenset(range(4)), N, frozenset([0])]) and shear != identity(4)
done("grp.nilpotent.false-trivial-on-n-and-quotient-is-trivial")

# --- grp.nilpotent.false-series-preserving-is-nilpotent ----------------------------------------------------
auts = V.automorphisms()
assert len(auts) == 6 and map_group_class(V, auts) is None
E3 = abelian(2, 2, 2)
auts = E3.automorphisms()
assert len(auts) == 168
line = frozenset([0, E3.i((1, 0, 0))])
pres = [a for a in auts if frozenset(a[x] for x in line) == line]
assert len(pres) == 24 and map_group_class(E3, pres) is None
quot = {frozenset(E3.m(g, z) for z in line) for g in range(8)}
images = {tuple(sorted((min(c), min(frozenset(a[g] for g in c))) for c in quot)) for a in pres}
assert len(images) == 6  # the action on C_2^3 / <e_1> gives all of GL_2(F_2)
done("grp.nilpotent.false-series-preserving-is-nilpotent")

# --- grp.nilpotent.false-stability-group-abelian ---------------------------------------------------------
e1 = frozenset(E3.i(v) for v in [(0, 0, 0), (1, 0, 0)])
e12 = frozenset(E3.i(v) for v in product(range(2), range(2), [0]))
st = stability_group(E3, auts, [frozenset(range(8)), e12, e1, frozenset([0])])
assert len(st) == 8 and not is_abelian_maps(st) and map_group_class(E3, st) == 2
# isomorphic to D_4: exactly two elements of order 4 and five of order 2
orders = sorted(map_order(a) for a in st)
assert orders == [1, 2, 2, 2, 2, 2, 4, 4]
terms3 = [frozenset(range(8)), e12, e1, frozenset([0])]
def depth_at_least(a, j):
    return all(E3.m(E3.inv[x], a[x]) in terms3[min(i + j, 3)] for i in range(3) for x in terms3[i])
A2 = [a for a in st if depth_at_least(a, 2)]
assert len(A2) == 2
v1, v2, v3 = E3.i((1, 0, 0)), E3.i((0, 1, 0)), E3.i((0, 0, 1))
a13 = next(a for a in A2 if a != identity(8))
assert a13[v1] == v1 and a13[v2] == v2 and a13[v3] == E3.m(v3, v1)  # the matrix 1 + E_13
commutators = {compose(compose(inverse_map(a), inverse_map(b)), compose(a, b)) for a in st for b in st}
assert commutators == set(A2)
done("grp.nilpotent.false-stability-group-abelian")

# --- grp.nilpotent.false-trivial-on-frattini-quotient --------------------------------------------------
PHI_C4 = frattini(C4)
assert PHI_C4 == N2
PHI_D4 = frattini(D4)
assert PHI_D4 == Z_D4
cos = {frozenset(D4.m(g, z) for z in PHI_D4) for g in range(8)}
ker_d4 = [a for a in AUT_D4 if all(frozenset(a[g] for g in c) == c for c in cos)]
assert set(ker_d4) == inn_d4
done("grp.nilpotent.false-trivial-on-frattini-quotient")

# --- x.grp.nilpotent.stability-groups.01 -----------------------------------------------------------------
def iso_type_order_4(maps):
    return "C4" if any(map_order(a) == 4 for a in maps) else "V4"

st = stability_group(C4, C4.automorphisms(), [frozenset(range(4)), N2, frozenset([0])])
assert len(st) == 2
st = stability_group(V, V.automorphisms(), [frozenset(range(4)), N, frozenset([0])])
assert len(st) == 2
st = stability_group(C4C2, AUT, [G0, Omega1, frozenset([0])])
assert len(st) == 4 and iso_type_order_4(st) == "V4"
x4, y2 = C4C2.i((1, 0)), C4C2.i((0, 1))
assert {a[x4] for a in st} == {C4C2.i(v) for v in [(1, 0), (3, 0), (1, 1), (3, 1)]} and all(a[y2] == y2 for a in st)
st = stability_group(D4, AUT_D4, [frozenset(range(8)), RN, Z_D4, frozenset([0])])
assert len(st) == 8 and set(st) == set(AUT_D4) and map_group_class(D4, st) == 2
assert sorted(map_order(a) for a in st) == [1, 2, 2, 2, 2, 2, 4, 4]
st = stability_group(Q8, AUT_Q8, [frozenset(range(8)), Z_Q8, frozenset([0])])
assert len(st) == 4 and iso_type_order_4(st) == "V4"
done("x.grp.nilpotent.stability-groups.01")

# --- x.grp.nilpotent.stability-groups.02: the Heisenberg group of order 27 --------------------------------
H = Group([(1, 1, 0, 0, 1, 0, 0, 0, 1), (1, 0, 0, 0, 1, 1, 0, 0, 1)], mat_mul(3), (1, 0, 0, 0, 1, 0, 0, 0, 1))
assert H.n == 27
ZH, DH = H.centre(), H.derived()
assert ZH == DH and len(ZH) == 3
AUT_H = H.automorphisms()
st = stability_group(H, AUT_H, [frozenset(range(27)), DH, frozenset([0])])
inn_h = {inner(H, g) for g in range(27)}
assert len(st) == 9 and set(st) == inn_h
# every automorphism trivial on H/H' fixes H' elementwise
triv_top = [a for a in AUT_H if all(H.m(H.inv[g], a[g]) in DH for g in range(27))]
assert set(triv_top) == set(st)
# |Aut(H)| attains the bound p^{d(n-d)} |GL_d(F_p)| with p = 3, n = 3, d = 2
assert len(AUT_H) == 3 ** 2 * gl_order(2, 3) == 432
done("x.grp.nilpotent.stability-groups.02")

# --- x.grp.nilpotent.stability-groups.03 -------------------------------------------------------------------
# (a) instance: in D_4 the stability group of D_4 > Z > 1 is normal in the group preserving the chain (all of Aut)
for b in AUT_D4:
    for a in stab_d4_z:
        assert compose(compose(b, a), inverse_map(b)) in stab_d4_z
# (b) C_11: x -> x^3 has order 5 and is central (G abelian)
C11 = abelian(11)
a3 = tuple(C11.i(((3 * v[0]) % 11,)) for v in C11.el)
assert map_order(a3) == 5 and 11 % 5 != 0
# (d) Aut_c(C_2 x C_2) = Aut = S_3, not abelian
assert not is_abelian_maps(V.automorphisms())
done("x.grp.nilpotent.stability-groups.03 (parts (b) and (d); an instance of (a) only)")

# --- x.grp.nilpotent.stability-groups.04 -------------------------------------------------------------------
st = stability_group(D4, AUT_D4, [frozenset(range(8)), RN, frozenset([0])])
assert len(st) == 4 and iso_type_order_4(st) == "C4"
# Hom(D_4/<r>, Z(<r>)) = Hom(C_2, C_4) has two elements
assert len([t for t in range(4) if (2 * t) % 4 == 0]) == 2
done("x.grp.nilpotent.stability-groups.04")

# --- x.grp.nilpotent.stability-groups.05: instance ---------------------------------------------------------
D6, r6, s6 = dihedral(6)
AUT_D6 = D6.automorphisms()
assert len(AUT_D6) == 12
beta = next(a for a in AUT_D6 if a[D6.i(r6)] == D6.i(r6)
            and a[D6.i(s6)] == D6.m(D6.i(r6), D6.i(r6), D6.i(r6), D6.i(s6)))
DD6 = D6.derived()
assert all(beta[g] == g for g in DD6) and len(DD6) == 3
done("x.grp.nilpotent.stability-groups.05 (an instance of (a) only)")

# --- x.grp.nilpotent.stability-groups.06 -------------------------------------------------------------------
def non_inner_central(G):
    auts = G.automorphisms()
    inn = {inner(G, g) for g in range(G.n)}
    return [a for a in central_auts(G, auts) if a not in inn]

D5, _, _ = dihedral(5)
for G in (S3, D4, Q8, D5):
    assert non_inner_central(G) == []
assert len(D5.centre()) == 1 and len(S3.centre()) == 1
assert len(central_auts(D6, AUT_D6)) == 2 and non_inner_central(D6) == [beta]
Dic3 = semidirect_cyclic(3, 4, 2)  # c = x of order 3, t = y of order 4, t c t^-1 = c^2 = c^-1
assert Dic3.n == 12 and len(Dic3.centre()) == 2
nic = non_inner_central(Dic3)
assert len(central_auts(Dic3, Dic3.automorphisms())) == 2 and len(nic) == 1
c, t = Dic3.i((1, 0)), Dic3.i((0, 1))
assert nic[0][c] == c and nic[0][t] == Dic3.inv[t]
assert len(A4.centre()) == 1 and non_inner_central(A4) == []
assert D6.derived() == D6.generated([D6.m(D6.i(r6), D6.i(r6))])
done("x.grp.nilpotent.stability-groups.06")

# --- x.grp.nilpotent.stability-groups.07 -------------------------------------------------------------------
C8 = abelian(8)
table = {}
for name, G in [("C8", C8), ("C4xC2", C4C2), ("C2^3", E3), ("D4", D4), ("Q8", Q8), ("C8xC2", abelian(8, 2))]:
    auts = {"D4": AUT_D4, "Q8": AUT_Q8}.get(name) or G.automorphisms()
    Ph = frattini(G)
    assert Ph == G.generated([G.m(x, x) for x in range(G.n)])  # for 2-groups Phi is generated by the squares
    q = G.n // len(Ph)
    d = q.bit_length() - 1
    nexp = G.n.bit_length() - 1
    cs = {frozenset(G.m(g, z) for z in Ph) for g in range(G.n)}
    ker = [a for a in auts if all(frozenset(a[g] for g in cc) == cc for cc in cs)]
    bound = 2 ** (d * (nexp - d)) * gl_order(d, 2)
    assert bound % len(auts) == 0 and (2 ** (d * (nexp - d))) % len(ker) == 0
    table[name] = (len(auts), d, bound, len(ker), len(auts) // len(ker))
assert table == {"C8": (4, 1, 4, 4, 1), "C4xC2": (8, 2, 24, 4, 2), "C2^3": (168, 3, 168, 1, 168),
                 "D4": (8, 2, 24, 4, 2), "Q8": (24, 2, 24, 4, 6), "C8xC2": (16, 2, 96, 8, 2)}
done("x.grp.nilpotent.stability-groups.07")

# --- x.grp.nilpotent.stability-groups.08: instances ---------------------------------------------------------
for G, auts in [(D4, AUT_D4), (Q8, AUT_Q8), (C4C2, AUT), (H, AUT_H)]:
    Ph = frattini(G)
    cs = {frozenset(G.m(g, z) for z in Ph) for g in range(G.n)}
    ker = [a for a in auts if all(frozenset(a[g] for g in cc) == cc for cc in cs)]
    gens = G.gens
    tuples = list(product(*[[G.m(g, z) for z in Ph] for g in gens]))
    assert all(G.generated(list(tp)) == frozenset(range(G.n)) for tp in tuples)
    for tp in tuples[:5]:
        assert [a for a in ker if all(a[y] == y for y in tp)] == [identity(G.n)]
    assert len(Ph) ** len(gens) % len(ker) == 0
done("x.grp.nilpotent.stability-groups.08 (instances D_4, Q_8, C_4 x C_2, Heisenberg of order 27 only)")

# --- x.grp.nilpotent.stability-groups.09: |S| for chains of subspaces of F_2^4 --------------------------------
p, n = 2, 4
vecs = list(product(range(p), repeat=n))
mats = [m for m in product(range(p), repeat=n * n) if len({apply4(m, v) for v in vecs}) == p ** n]
assert len(mats) == gl_order(4, 2)
def sub(k):
    return set(v for v in vecs if all(v[t] == 0 for t in range(k, n)))
for dims in [(4, 2, 0), (4, 3, 1, 0), (4, 1, 0), (4, 3, 0), (4, 2, 1, 0)]:
    chain = [sub(k) for k in dims]
    st = [m for m in mats if all(tuple((a - b) % p for a, b in zip(apply4(m, v), v)) in chain[k + 1]
                                for k in range(len(chain) - 1) for v in chain[k])]
    ds = [dims[k] - dims[k + 1] for k in range(len(dims) - 1)]
    expo = sum(ds[i] * ds[j] for i in range(len(ds)) for j in range(i + 1, len(ds)))
    assert len(st) == p ** expo
done("x.grp.nilpotent.stability-groups.09 (instances in F_2^4 only)")

# x.grp.nilpotent.stability-groups.09 (Where else): stability groups of chains of subspaces of F_2^3 have orders 1, 4, 8
vecs_3 = list(product(range(2), repeat=3))
def app3(m, v):
    return tuple(sum(m[3 * r + c] * v[c] for c in range(3)) % 2 for r in range(3))
mats_3 = [m for m in product(range(2), repeat=9) if len({app3(m, v) for v in vecs_3}) == 8]
assert len(mats_3) == 168
subspaces = {frozenset(tuple(sum(c * w[t] for c, w in zip(cs, ws)) % 2 for t in range(3))
                       for cs in product(range(2), repeat=len(ws)))
             for k in range(4) for ws in product(vecs_3, repeat=k)}
assert len(subspaces) == 16
def chains_from(top):
    if len(top) == 1:
        return [[top]]
    return [[top] + c for W in subspaces if W < top for c in chains_from(W)]
stab_orders = set()
for ch in chains_from(frozenset(vecs_3)):
    stab_orders.add(sum(1 for m in mats_3 if all(tuple((a - b) % 2 for a, b in zip(app3(m, v), v)) in ch[k + 1]
                                                 for k in range(len(ch) - 1) for v in ch[k])))
assert stab_orders == {1, 4, 8}
done("x.grp.nilpotent.stability-groups.09 (Where else: the orders 1, 4, 8 in F_2^3 only)")

# --- x.grp.nilpotent.stability-groups.10: the orders allowed by the dependencies stated in the solution --------
deps = {"B": set(), "E": {"B"}, "F": {"E"}, "A": {"B", "E"}, "C": {"A", "B", "F"}}
allowed = sorted("".join(o) for o in permutations("ABCEF")
                 if all(o.index(d) < o.index(x) for x in deps for d in deps[x]))
assert allowed == ["BEAFC", "BEFAC"]
done("x.grp.nilpotent.stability-groups.10 (the count of orders allowed by the stated dependencies only)")

# --- x.grp.nilpotent.stability-groups.11: the witness C_7 x| C_3 --------------------------------------------
F21 = semidirect_cyclic(7, 3, 2)
x7, y3 = F21.i((1, 0)), F21.i((0, 1))
D21 = F21.derived()
assert D21 == F21.generated([x7]) and len(D21) == 7
alpha = next(a for a in F21.automorphisms() if a[x7] == F21.inv[x7] and a[y3] == y3)
assert map_order(alpha) == 2 and all(F21.m(F21.inv[g], alpha[g]) in D21 for g in range(21))
assert gcd(2, 21) == 1
assert F21.comm(x7, y3) == F21.i((3, 0))
done("x.grp.nilpotent.stability-groups.11 (the witness only)")

# --- x.grp.nilpotent.stability-groups.13: an instance ---------------------------------------------------------
# a 2-subgroup of GL_3(F_2): the conjugate of the upper unitriangular group by a permutation matrix
p = 2
vecs3 = list(product(range(2), repeat=3))
def apply3(m, v):
    return tuple(sum(m[3 * r + c] * v[c] for c in range(3)) % 2 for r in range(3))
U3 = [m for m in product(range(2), repeat=9) if m[0] == m[4] == m[8] == 1 and m[3] == m[6] == m[7] == 0]
P = (0, 0, 1, 1, 0, 0, 0, 1, 0)
Pinv = (0, 1, 0, 0, 0, 1, 1, 0, 0)
assert mat_mul(2)(P, Pinv) == (1, 0, 0, 0, 1, 0, 0, 0, 1)
conj = [mat_mul(2)(mat_mul(2)(P, m), Pinv) for m in U3]
fixed = [v for v in vecs3 if v != (0, 0, 0) and all(apply3(m, v) == v for m in conj)]
assert len(fixed) == 1  # one non-zero common fixed vector, as the congruence predicts (number of fixed vectors 2, even)
done("x.grp.nilpotent.stability-groups.13 (an instance only)")

# --- x.grp.nilpotent.stability-groups.14 ---------------------------------------------------------------------
def aut_order_abelian(a, b):
    return len(abelian(2 ** a, 2 ** b).automorphisms())

for (a, b) in [(1, 2), (1, 3), (2, 3)]:
    o = aut_order_abelian(a, b)
    assert o & (o - 1) == 0  # a power of 2
    G = abelian(2 ** a, 2 ** b)
    auts = G.automorphisms()
    mods = (2 ** a, 2 ** b)
    def omega(j):
        return frozenset(G.i(v) for v in G.el if all((2 ** j * c) % m == 0 for c, m in zip(v, mods)))
    def times(k):
        return frozenset(G.i(tuple((2 ** k * c) % m for c, m in zip(v, mods))) for v in G.el)
    terms = []
    for j in range(a):
        terms.append(omega(j))
        terms.append(frozenset(G.m(u, w) for u in omega(j) for w in times(b - j - 1)))
    for j in range(a, b + 1):
        terms.append(omega(j))
    assert [len(T) for T in terms] == [2 ** k for k in range(a + b + 1)]
    assert all(terms[k] < terms[k + 1] for k in range(len(terms) - 1))
    assert all(frozenset(al[x] for x in T) == T for al in auts for T in terms)
    chain = list(reversed(terms))
    assert len(stability_group(G, auts, chain)) == len(auts)
assert aut_order_abelian(1, 1) == 6 and aut_order_abelian(2, 2) == 96
done("x.grp.nilpotent.stability-groups.14 (instances (a, b) = (1, 2), (1, 3), (2, 3), (1, 1), (2, 2))")

# --- x.grp.nilpotent.stability-groups.15: instances -------------------------------------------------------------
def mmul(A, B):
    return tuple(tuple(sum(A[r][t] * B[t][c] for t in range(len(B))) for c in range(len(B[0]))) for r in range(len(A)))

def finite_order(A, bound=12):
    Id = tuple(tuple(1 if r == c else 0 for c in range(len(A))) for r in range(len(A)))
    X = A
    for k in range(1, bound + 1):
        if X == Id:
            return k
        X = mmul(X, A)
    return None

rng = range(-4, 5)
Id2 = ((1, 0), (0, 1))
mod3, mod2, mod4 = [], [], []
for a, b, c, d in product(rng, repeat=4):
    if a * d - b * c not in (1, -1):
        continue
    A = ((a, b), (c, d))
    k = finite_order(A)
    if k is None or A == Id2:
        continue
    if (a - 1) % 3 == b % 3 == c % 3 == (d - 1) % 3 == 0:
        mod3.append(A)
    if (a - 1) % 4 == b % 4 == c % 4 == (d - 1) % 4 == 0:
        mod4.append(A)
    if (a - 1) % 2 == b % 2 == c % 2 == (d - 1) % 2 == 0:
        mod2.append(A)
assert mod3 == [] and mod4 == [] and ((-1, 0), (0, -1)) in mod2 and ((1, 0), (0, -1)) in mod2
done("x.grp.nilpotent.stability-groups.15 (instances in GL_2(Z) with small entries only)")
