"""Checks of the concrete claims in 10-symmetric-group-s4.md.

Run from the cluster directory: python3 checks/s4.py
Plain Python; no sympy. A permutation of {1, ..., n} is a tuple p with p[i - 1] = image of i.
Products follow the lesson: mul(s, t) is s after t, (st)(i) = s(t(i)), right to left.
"""
from itertools import combinations, permutations, product
from math import factorial, gcd


def P(text, n=4):
    """Permutation from 1-based cycle notation such as '(1 2)(3 4)'; '' or 'e' is the identity."""
    img = list(range(1, n + 1))
    for chunk in text.replace("e", "").split(")"):
        chunk = chunk.strip().lstrip("(")
        if not chunk:
            continue
        pts = [int(x) for x in chunk.split()]
        for a, b in zip(pts, pts[1:] + pts[:1]):
            img[a - 1] = b
    return tuple(img)


def mul(*ps):
    """p1 p2 ... pk: apply pk first and p1 last."""
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[out[i] - 1] for i in range(len(out)))
    return out


def inv(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x - 1] = i + 1
    return tuple(q)


def ident(n):
    return tuple(range(1, n + 1))


def order(p):
    k, q = 1, p
    while q != ident(len(p)):
        q, k = mul(p, q), k + 1
    return k


def conj(g, x):
    return mul(g, x, inv(g))


def cycle_type(p):
    seen, lens = set(), []
    for i in range(1, len(p) + 1):
        if i not in seen:
            j, L = i, 0
            while j not in seen:
                seen.add(j)
                j, L = p[j - 1], L + 1
            lens.append(L)
    return tuple(sorted(lens, reverse=True))


def sign(p):
    return (-1) ** sum(L - 1 for L in cycle_type(p))


def closure(gens, n=4):
    elts = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in elts:
                elts.add(y)
                frontier.append(y)
    return frozenset(elts)


def S(n):
    return [tuple(p) for p in permutations(range(1, n + 1))]


def done(unit):
    print("ok", unit)


S4 = S(4)
E = ident(4)
assert len(S4) == 24
v1, v2, v3 = P("(1 4)(2 3)"), P("(2 4)(1 3)"), P("(3 4)(1 2)")
V = frozenset({E, v1, v2, v3})
A4 = frozenset(p for p in S4 if sign(p) == 1)


def stab_point(x):
    return frozenset(p for p in S4 if p[x - 1] == x)


def split_img(g, sp):
    return frozenset(frozenset(g[i - 1] for i in block) for block in sp)


def splitting(a, b, c, d):
    return frozenset({frozenset({a, b}), frozenset({c, d})})


Pi = {1: splitting(1, 4, 2, 3), 2: splitting(2, 4, 1, 3), 3: splitting(3, 4, 1, 2)}
name_of = {sp: k for k, sp in Pi.items()}


def phi(g):
    """The permutation of {1, 2, 3} that g makes of the splittings Pi_1, Pi_2, Pi_3."""
    return tuple(name_of[split_img(g, Pi[k])] for k in (1, 2, 3))


# --- grp.zoo.pair-diagonals-and-pairings ------------------------------------------
def mm(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def mv(a, v):
    return tuple(sum(a[i][k] * v[k] for k in range(3)) for i in range(3))


def det3(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def signed_perm_matrices():
    out = []
    for perm in permutations(range(3)):
        for signs in product((1, -1), repeat=3):
            m = [[0] * 3 for _ in range(3)]
            for col in range(3):
                m[perm[col]][col] = signs[col]
            out.append(tuple(tuple(r) for r in m))
    return out


def from_map(f):
    """Matrix of the linear map given on coordinates."""
    cols = [f(*e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    return tuple(tuple(cols[j][i] for j in range(3)) for i in range(3))


SPM = signed_perm_matrices()
assert len(SPM) == 48
R = [m for m in SPM if det3(m) == 1]
assert len(R) == 24 and 6 * 4 * 1 == 24
Rset = set(R)
assert all(mm(a, b) in Rset for a in R for b in R)
corners = set(product((1, -1), repeat=3))
assert all({mv(m, c) for c in corners} == corners for m in R)
u = {1: (1, 1, 1), 2: (-1, 1, 1), 3: (1, -1, 1), 4: (1, 1, -1)}


def diag_of(vec):
    for k, w in u.items():
        if vec == w or vec == tuple(-x for x in w):
            return k
    raise AssertionError(vec)


def theta(m):
    return tuple(diag_of(mv(m, u[k])) for k in (1, 2, 3, 4))


quarter = from_map(lambda x, y, z: (-y, x, z))
half_face = from_map(lambda x, y, z: (-x, -y, z))
third = from_map(lambda x, y, z: (z, x, y))
half_edge = from_map(lambda x, y, z: (-x, z, y))
I3 = from_map(lambda x, y, z: (x, y, z))
assert all(m in Rset for m in (quarter, half_face, third, half_edge, I3))
assert theta(I3) == E
assert theta(quarter) == P("(1 2 4 3)")
assert theta(half_face) == P("(1 4)(2 3)")
assert theta(third) == P("(2 3 4)")
assert theta(half_edge) == P("(1 2)")
assert [mv(quarter, w) for w in (u[1], u[2], u[4], u[3])] == [(-1, 1, 1), (-1, -1, 1), (-1, 1, -1), (1, 1, 1)]
# kinds of rotation: by trace and order of the matrix; counts 1, 6, 3, 8, 6, matching the cycle types
def mat_order(m):
    k, q = 1, m
    while q != I3:
        q, k = mm(m, q), k + 1
    return k


def trace(m):
    return m[0][0] + m[1][1] + m[2][2]


kinds = {}
for m in R:
    key = (mat_order(m), trace(m))
    kinds.setdefault(key, []).append(m)
# identity (1, 3); quarter turns order 4 trace 1; face half turns order 2 trace -1 with axis a coordinate axis;
# third turns order 3 trace 0; edge half turns order 2 trace -1 with axis not a coordinate axis
assert len(kinds[(1, 3)]) == 1 and len(kinds[(4, 1)]) == 6 and len(kinds[(3, 0)]) == 8
halves = kinds[(2, -1)]
assert len(halves) == 9
face_halves = [m for m in halves if all(m[i][j] == 0 for i in range(3) for j in range(3) if i != j)]
edge_halves = [m for m in halves if m not in face_halves]
assert len(face_halves) == 3 and len(edge_halves) == 6
assert half_face in face_halves and half_edge in edge_halves
for ms, ct in ((kinds[(4, 1)], (4,)), (face_halves, (2, 2)), (kinds[(3, 0)], (3, 1)), (edge_halves, (2, 1, 1))):
    assert all(cycle_type(theta(m)) == ct for m in ms)
fixed_counts = {(4,): 0, (2, 2): 0, (3, 1): 1, (2, 1, 1): 2, (1, 1, 1, 1): 4}
assert all(sum(theta(m)[i] == i + 1 for i in range(4)) == fixed_counts[cycle_type(theta(m))] for m in R)
assert [m for m in R if theta(m) == E] == [I3]
assert len({theta(m) for m in R}) == 24
assert all(theta(mm(a, b)) == mul(theta(a), theta(b)) for a in R for b in R)
# case 2
assert phi(P("(1 2 3)")) == (2, 3, 1)  # Pi_1 -> Pi_2, Pi_2 -> Pi_3, Pi_3 -> Pi_1
assert split_img(P("(1 2 3)"), Pi[3]) == Pi[1]
assert phi(P("(1 2)")) == (2, 1, 3)
assert phi(P("(1 2 3 4)")) == (3, 2, 1)
assert phi(P("(1 4)(2 3)")) == (1, 2, 3)
by_type_fixed = {(1, 1, 1, 1): 3, (2, 2): 3, (2, 1, 1): 1, (4,): 1, (3, 1): 0}
for g in S4:
    assert sum(phi(g)[k] == k + 1 for k in range(3)) == by_type_fixed[cycle_type(g)]
assert frozenset(g for g in S4 if phi(g) == (1, 2, 3)) == V
for s in permutations((1, 2, 3)):
    assert sum(phi(g) == s for g in S4) == 4
done("grp.zoo.pair-diagonals-and-pairings")

# --- grp.zoo.s4 (data sheet) -----------------------------------------------------
assert closure([P("(1 2)"), P("(1 2 3 4)")]) == frozenset(S4)
assert len(A4) == 12 and A4 == frozenset(p for p in S4 if cycle_type(p) in ((1, 1, 1, 1), (2, 2), (3, 1)))
assert mul(v1, v2) == v3 and mul(v2, v3) == v1 and mul(v3, v1) == v2 and all(mul(v, v) == E for v in V)
assert closure(list(V)) == V
order_counts = {}
for p in S4:
    order_counts[order(p)] = order_counts.get(order(p), 0) + 1
assert order_counts == {1: 1, 2: 9, 3: 8, 4: 6}
assert all(order(p) != 6 and order(p) != 12 for p in S4)
exp = 1
for p in S4:
    exp = exp * order(p) // gcd(exp, order(p))
assert exp == 12
done("grp.zoo.s4")

# --- grp.zoo.s4-cycle-types (both proofs) -----------------------------------------
type_counts = {}
for p in S4:
    type_counts[cycle_type(p)] = type_counts.get(cycle_type(p), 0) + 1
assert type_counts == {(1, 1, 1, 1): 1, (2, 1, 1): 6, (2, 2): 3, (3, 1): 8, (4,): 6}
expected = {(1, 1, 1, 1): (1, 1), (2, 1, 1): (2, -1), (2, 2): (2, 1), (3, 1): (3, 1), (4,): (4, -1)}
assert all((order(p), sign(p)) == expected[cycle_type(p)] for p in S4)
# signs again, by counting inversions (independent of the cycle-type formula used by sign())
def sign_inv(p):
    return (-1) ** sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])


assert all(sign_inv(p) == expected[cycle_type(p)][1] for p in S4)
# (a_1 ... a_r) = (a_1 a_r) ... (a_1 a_3)(a_1 a_2), for every 3-cycle and 4-cycle of S_4
for p in S4:
    ct = cycle_type(p)
    if ct in ((3, 1), (4,)):
        a = [i for i in range(1, 5) if p[i - 1] != i][0]
        cyc = [a]
        while p[cyc[-1] - 1] != a:
            cyc.append(p[cyc[-1] - 1])
        trs = [P("(%d %d)" % (a, b)) for b in reversed(cyc[1:])]
        assert mul(*trs) == p and len(trs) == len(cyc) - 1
assert mul(P("(1 3)"), P("(1 2)")) == P("(1 2 3)")
classes = {frozenset(conj(g, x) for g in S4) for x in S4}
assert sorted(len(c) for c in classes) == [1, 3, 6, 6, 8]
assert all(len({cycle_type(x) for x in c}) == 1 for c in classes)
assert len({cycle_type(next(iter(c))) for c in classes}) == 5


def centraliser(x, G=S4):
    return frozenset(g for g in G if mul(g, x) == mul(x, g))


assert centraliser(E) == frozenset(S4)
assert centraliser(P("(1 2)")) == frozenset(P(t) for t in ("e", "(1 2)", "(3 4)", "(1 2)(3 4)"))
assert centraliser(P("(1 2)(3 4)")) == frozenset(P(t) for t in (
    "e", "(1 2)", "(3 4)", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)", "(1 3 2 4)", "(1 4 2 3)"))
assert centraliser(P("(1 2 3)")) == closure([P("(1 2 3)")]) and len(closure([P("(1 2 3)")])) == 3
assert centraliser(P("(1 2 3 4)")) == closure([P("(1 2 3 4)")]) and len(closure([P("(1 2 3 4)")])) == 4
for x, size in (("(1 2)", 6), ("(1 2)(3 4)", 3), ("(1 2 3)", 8), ("(1 2 3 4)", 6)):
    assert 24 // len(centraliser(P(x))) == size == len({conj(g, P(x)) for g in S4})
assert [p for p in S4 if centraliser(p) == frozenset(S4)] == [E]
assert all(len(set(ct)) >= 1 and sum(ct) == 4 for ct in type_counts)
done("grp.zoo.s4-cycle-types")
done("grp.zoo.s4-cycle-types.proof-count-by-choosing-cycles")
done("grp.zoo.s4-cycle-types.proof-classes-from-centralisers")

# --- all subgroups by brute-force closure ---------------------------------------
subgroups = {closure([g]) for g in S4}
while True:
    new = {closure(list(H) + [g]) for H in subgroups for g in S4 if g not in H}
    if new <= subgroups:
        break
    subgroups |= new
by_order = {}
for H in subgroups:
    by_order[len(H)] = by_order.get(len(H), 0) + 1
assert len(subgroups) == 30
assert by_order == {1: 1, 2: 9, 3: 4, 4: 7, 6: 4, 8: 3, 12: 1, 24: 1}


def conj_sub(g, H):
    return frozenset(conj(g, h) for h in H)


def is_normal(H, G=S4):
    return all(conj_sub(g, H) == H for g in G)


def order_stats(H):
    out = {}
    for h in H:
        out[order(h)] = out.get(order(h), 0) + 1
    return tuple(sorted(out.items()))


sub_classes = {frozenset(conj_sub(g, H) for g in S4) for H in subgroups}
assert len(sub_classes) == 11
table = [
    ("e", [], 1, True),
    ("(1 2)", ["(1 2)"], 6, False),
    ("(1 2)(3 4)", ["(1 2)(3 4)"], 3, False),
    ("(1 2 3)", ["(1 2 3)"], 4, False),
    ("(1 2 3 4)", ["(1 2 3 4)"], 3, False),
    ("V", ["(1 4)(2 3)", "(2 4)(1 3)"], 1, True),
    ("K", ["(1 2)", "(3 4)"], 3, False),
    ("G4", ["(1 2)", "(1 2 3)"], 4, False),
    ("P3", ["(1 2)", "(1 3 2 4)"], 3, False),
    ("A4", ["(1 2 3)", "(1 2)(3 4)"], 1, True),
    ("S4", ["(1 2)", "(1 2 3 4)"], 1, True),
]
reps = {}
for name, gens, nconj, normal in table:
    H = closure([P(g) for g in gens])
    reps[name] = H
    cls = [c for c in sub_classes if H in c][0]
    assert len(cls) == nconj and is_normal(H) == normal, name
assert sum(n for _, _, n, _ in table) == 30
assert reps["V"] == V and reps["G4"] == stab_point(4) and reps["A4"] == A4
# isomorphism types by element-order statistics: K and V are both Klein four, C4 is cyclic
assert order_stats(reps["K"]) == order_stats(V) == ((1, 1), (2, 3))
assert order_stats(reps["(1 2 3 4)"]) == ((1, 1), (2, 1), (4, 2))
assert order_stats(reps["G4"]) == ((1, 1), (2, 3), (3, 2))
assert order_stats(reps["P3"]) == ((1, 1), (2, 5), (4, 2))
normal_subs = sorted((H for H in subgroups if is_normal(H)), key=len)
assert normal_subs == [frozenset({E}), V, A4, frozenset(S4)]
assert set(by_order) == {d for d in range(1, 25) if 24 % d == 0}
done("grp.zoo.s4-subgroups")
done("grp.zoo.s4-subgroups.proof-sort-by-order")

# --- grp.zoo.s4-subgroups-of-order-6 ---------------------------------------------
six = [H for H in subgroups if len(H) == 6]
assert set(six) == {stab_point(x) for x in (1, 2, 3, 4)} and len(six) == 4
assert all(not any(order(h) == 6 for h in H) for H in six)
assert all(any(conj_sub(g, stab_point(1)) == H for g in S4) for H in six)
# each G_x is S_3: restriction to the other three points is a bijective homomorphism
for x in (1, 2, 3, 4):
    others = [i for i in (1, 2, 3, 4) if i != x]
    res = {h: tuple(h[i - 1] for i in others) for h in stab_point(x)}
    assert len(set(res.values())) == 6
# no subgroup of order 6 contains a double transposition; each contains exactly two elements of order 3
assert all(not any(cycle_type(h) == (2, 2) for h in H) for H in six)
assert all(sum(order(h) == 3 for h in H) == 2 for H in six)
done("grp.zoo.s4-subgroups-of-order-6")
# the end of both proofs: G_x holds a transposition moving y for each y != x, and tau G_x tau^-1 = G_tau(x)
for x in (1, 2, 3, 4):
    for y in (1, 2, 3, 4):
        if y != x:
            assert any(cycle_type(h) == (2, 1, 1) and h[y - 1] != y for h in stab_point(x))
assert all(conj_sub(t, stab_point(x)) == stab_point(t[x - 1]) for t in S4 for x in (1, 2, 3, 4))
# the comparison after the two proofs: G_x meets A_4 in <c> for a 3-cycle c fixing x,
# and every permutation normalising <c> fixes x (so N(<c>) = G_x), for every 3-cycle c
for c in (p for p in S4 if order(p) == 3):
    x = next(i for i in (1, 2, 3, 4) if c[i - 1] == i)
    C3 = closure([c])
    assert stab_point(x) & A4 == C3
    assert frozenset(g for g in S4 if conj_sub(g, C3) == C3) == stab_point(x)
done("grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six")


def fixes_a_point(H, n):
    return any(all(h[i - 1] == i for h in H) for i in range(1, n + 1))


def has_long_cycle(H, n):
    return any(cycle_type(h)[0] == n - 1 for h in H)


# the pattern named after Proof B: a cycle of length n - 1 in H and n not dividing |H| force a fixed point
assert all(fixes_a_point(H, 4) for H in subgroups if has_long_cycle(H, 4) and len(H) % 4 != 0)
assert not fixes_a_point(V, 4)  # sizes 2 + 2 cover four points: divisibility alone does not force a fixed point
S5_list = S(5)
c4s = [g for g in S5_list if cycle_type(g)[0] == 4]
seen5 = set()
for g in c4s:
    for h in S5_list:
        H = closure([g, h], 5)
        if H in seen5:
            continue
        seen5.add(H)
        if len(H) % 5 != 0:
            assert fixes_a_point(H, 5)
assert {len(H) for H in seen5 if len(H) % 5 != 0} == {4, 8, 24} and {len(H) for H in seen5 if len(H) % 5 == 0} == {20, 120}
print("ok pattern after Proof B on subgroups of order 6 (tested on S_4 and S_5)")

# --- grp.zoo.s4-normal-series --------------------------------------------------
sizes = [6, 3, 8, 6]
sums = sorted({1 + sum(c) for r in range(5) for c in combinations(sizes, r)})
assert sums == [1, 4, 7, 9, 10, 12, 13, 15, 16, 18, 21, 24]
assert [s for s in sums if 24 % s == 0] == [1, 4, 12, 24]
assert mul(P("(1 2)"), P("(1 3)")) == P("(1 3 2)")
comm = mul(P("(1 2)"), P("(1 3)"), inv(P("(1 2)")), inv(P("(1 3)")))
assert comm == P("(1 2 3)") == mul(P("(1 3 2)"), P("(1 3 2)"))
commutators = {mul(x, y, inv(x), inv(y)) for x in S4 for y in S4}
assert closure(list(commutators)) == A4
assert len(A4) // len(V) == 3 and 24 // len(A4) == 2
done("grp.zoo.s4-normal-series")
done("grp.zoo.s4-normal-series.proof-unions-of-classes")

# --- grp.zoo.s4-quotient-by-v4 ---------------------------------------------------
assert all(phi(mul(g, h)) == tuple(phi(g)[phi(h)[k] - 1] for k in range(3)) for g in S4 for h in S4)
assert frozenset(g for g in S4 if phi(g) == (1, 2, 3)) == V
assert len({phi(g) for g in S4}) == 6
assert phi(P("(1 2)")) == (2, 1, 3) and phi(P("(1 2 3)")) == (2, 3, 1)  # order 2, order 3 on the splittings
assert closure([phi(P("(1 2)")), phi(P("(1 2 3)"))], 3) == frozenset(S(3))
assert sum(phi(g) == (1, 2, 3) for g in S4) == 24 // 6 == len(V)
for x in (1, 2, 3, 4):
    Gx = stab_point(x)
    assert Gx & V == frozenset({E})
    assert {mul(g, v) for g in Gx for v in V} == set(S4)
    assert len({frozenset(mul(g, v) for v in V) for g in Gx}) == 6  # sigma -> sigma V injective
for s in stab_point(4):
    assert phi(s) == (s[0], s[1], s[2])  # Pi_k -> Pi_{s(k)}
    vk = {1: v1, 2: v2, 3: v3}
    assert all(conj(s, vk[k]) == vk[s[k - 1]] for k in (1, 2, 3))
assert {tuple(s[k - 1] for k in (1, 2, 3)) for s in stab_point(4)} == set(permutations((1, 2, 3)))
done("grp.zoo.s4-quotient-by-v4")
done("grp.zoo.s4-quotient-by-v4.proof-act-on-the-three-pairings")
done("grp.zoo.s4-quotient-by-v4.proof-point-stabiliser-is-a-complement")

# --- grp.zoo.s4-cube -------------------------------------------------------------
assert det3(tuple(u[k] for k in (2, 3, 4))) in (4, -4)
assert tuple(sum(x) for x in zip(u[2], u[3], u[4])) == u[1]
assert det3(from_map(lambda x, y, z: (-x, -y, -z))) == -1
# orbit of the face centre e3 has 6 points; its stabiliser has 4 elements
orbit = {mv(m, (0, 0, 1)) for m in R}
assert len(orbit) == 6 and len([m for m in R if mv(m, (0, 0, 1)) == (0, 0, 1)]) == 4
done("grp.zoo.s4-cube")
done("grp.zoo.s4-cube.proof-act-on-the-four-diagonals")

# --- grp.zoo.s4-sylow-subgroups --------------------------------------------------
eights = [H for H in subgroups if len(H) == 8]
P_k = {k: frozenset(g for g in S4 if split_img(g, Pi[k]) == Pi[k]) for k in (1, 2, 3)}
assert set(eights) == set(P_k.values()) and len(eights) == 3
vk = {1: v1, 2: v2, 3: v3}
assert all(P_k[k] == centraliser(vk[k]) for k in (1, 2, 3))
assert all(V <= H for H in eights)
assert all(P_k[a] & P_k[b] == V for a, b in combinations((1, 2, 3), 2))
assert P_k[3] == frozenset(P(t) for t in ("e", "(1 4)(2 3)", "(2 4)(1 3)", "(3 4)(1 2)", "(1 2)", "(3 4)", "(1 3 2 4)", "(1 4 2 3)"))
assert mul(P("(1 2)"), v1) == P("(1 4 2 3)") and mul(P("(1 2)"), v2) == P("(1 3 2 4)") and mul(P("(1 2)"), v3) == P("(3 4)")
# P_3 is the symmetry group of the square with corners 1, 3, 2, 4 in order: generated by the
# rotation (1 3 2 4) and a reflection fixing two opposite corners, (3 4)
assert closure([P("(1 3 2 4)"), P("(3 4)")]) == P_k[3]
# preimages under phi of the subgroups of order 2 of Sym(Pi)
for k in (1, 2, 3):
    assert P_k[k] == frozenset(g for g in S4 if phi(g)[k - 1] == k)
threes = [H for H in subgroups if len(H) == 3]
assert len(threes) == 4 and all(any(H <= stab_point(x) for x in (1, 2, 3, 4)) for H in threes)
done("grp.zoo.s4-sylow-subgroups")
done("grp.zoo.s4-sylow-subgroups.proof-stabilisers-of-the-splittings")

# --- examples ----------------------------------------------------------------------
def derived(G):
    return closure([mul(x, y, inv(x), inv(y)) for x in G for y in G])


assert derived(S4) == A4 and derived(A4) == V and derived(V) == frozenset({E})
x3, y3 = P("(1 2 3)"), P("(1 2 4)")
assert mul(x3, y3, inv(x3), inv(y3)) == v3 and inv(y3) == P("(1 4 2)") and inv(x3) == P("(1 3 2)")
assert is_normal(derived(A4)) and sorted((H for H in subgroups if is_normal(H) and H <= V), key=len) == [frozenset({E}), V]
chain = [frozenset({E}), closure([v1]), V, A4, frozenset(S4)]
for small, big in zip(chain, chain[1:]):
    assert small <= big and is_normal(small, big) and len(big) // len(small) in (2, 3)
assert [len(big) // len(small) for small, big in zip(chain, chain[1:])] == [2, 2, 3, 2]
assert {conj_sub(g, closure([v1])) for g in S4} == {closure([v1]), closure([v2]), closure([v3])}
assert not is_normal(closure([v1]))
assert [H for H in subgroups if is_normal(H) and 1 < len(H) < 4] == []
done("grp.zoo.eg-s4-series")
induced = {tuple(conj(s, vk[k]) for k in (1, 2, 3)) for s in stab_point(4)}
assert len(induced) == 6
# affine maps w -> A w + b of F_2^2 on its four points; points numbered 1..4 as 00, 10, 01, 11
pts = [(0, 0), (1, 0), (0, 1), (1, 1)]
GL22 = [((a, b), (c, d)) for a, b, c, d in product((0, 1), repeat=4) if (a * d - b * c) % 2 == 1]
assert len(GL22) == 6
affine = set()
for A in GL22:
    for bvec in pts:
        img = []
        for w in pts:
            y = ((A[0][0] * w[0] + A[0][1] * w[1] + bvec[0]) % 2, (A[1][0] * w[0] + A[1][1] * w[1] + bvec[1]) % 2)
            img.append(pts.index(y) + 1)
        affine.add(tuple(img))
assert affine == set(S4)
done("grp.zoo.eg-s4-semidirect")

# --- false statements ---------------------------------------------------------------
t, d = P("(1 2)"), P("(1 2)(3 4)")
assert order(t) == order(d) == 2 and all(conj(g, t) != d for g in S4)
assert len(centraliser(t)) == 4 and len(centraliser(d)) == 8
done("grp.zoo.false-permutations-of-equal-order-are-conjugate")
K = reps["K"]
assert K == frozenset(P(x) for x in ("e", "(1 2)", "(3 4)", "(1 2)(3 4)"))
assert order_stats(K) == order_stats(V) and all(conj_sub(g, V) != K for g in S4)
assert all(conj_sub(g, closure([t])) != closure([d]) for g in S4)
done("grp.zoo.false-isomorphic-subgroups-are-conjugate")
assert is_normal(V) and len(V) == 4 and 24 // len(V) == 6 and is_normal(V, A4)
assert frozenset(g for g in S4 if phi(g) == (1, 2, 3)) == V and V not in (frozenset({E}), A4, frozenset(S4))
assert all(N & A4 != frozenset({E}) for N in normal_subs if len(N) > 1) and V & A4 == V != A4
for n in (3, 4, 5):
    Sn = S(n)
    assert [g for g in Sn if all(mul(g, h) == mul(h, g) for h in Sn)] == [ident(n)]
done("grp.zoo.false-normal-subgroups-of-sn-have-index-at-most-two")
invols = [p for p in S4 if order(p) == 2]
assert len(invols) == 9 and sum(cycle_type(p) == (2, 1, 1) for p in invols) == 6
assert all(sign(p) == 1 for p in invols if cycle_type(p) == (2, 2))
done("grp.zoo.false-involutions-in-sn-are-transpositions")
assert set(by_order) == {1, 2, 3, 4, 6, 8, 12, 24}
assert [p for p in S4 if centraliser(p) == frozenset(S4)] == [E]
assert all(not is_normal(H) for H in eights)
assert not any(len(H) == 6 and H <= A4 for H in subgroups)
# each subgroup of order 6 is some G_x and contains the three transpositions fixing x, which are odd
for x in (1, 2, 3, 4):
    tx = {h for h in stab_point(x) if cycle_type(h) == (2, 1, 1)}
    assert len(tx) == 3 and all(sign(t) == -1 for t in tx)
done("grp.zoo.false-subgroups-of-every-order-means-nilpotent")

# --- exercises ----------------------------------------------------------------------
listed3 = {P(x) for x in ("(1 2 3)", "(1 3 2)", "(1 2 4)", "(1 4 2)", "(1 3 4)", "(1 4 3)", "(2 3 4)", "(2 4 3)")}
assert listed3 == {p for p in S4 if order(p) == 3} and len(listed3) == 8
done("x.grp.zoo.symmetric-group-s4.01")
listed2 = {P(x) for x in ("(1 2)", "(1 3)", "(1 4)", "(2 3)", "(2 4)", "(3 4)", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)")}
assert listed2 == {p for p in S4 if p != E and mul(p, p) == E}
done("x.grp.zoo.symmetric-group-s4.02")
assert all(v[3] != 4 for v in (v1, v2, v3)) and all(all(v[i] != i + 1 for i in range(4)) for v in (v1, v2, v3))
assert stab_point(4) & V == frozenset({E})
done("x.grp.zoo.symmetric-group-s4.04")
# Exercise 5
assert not any(order(p) == 6 for p in S4)
C4 = closure([P("(1 2 3 4)")])
assert C4 == frozenset(P(x) for x in ("e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)"))
assert conj(P("(1 2)"), P("(1 2 3 4)")) == P("(1 3 4 2)") and P("(1 3 4 2)") not in C4
assert conj(P("(2 3)"), P("(1 2)")) == P("(1 3)") and P("(1 3)") not in K
assert [H for H in subgroups if len(H) == 4 and is_normal(H)] == [V]
assert all(is_normal(H) for H in subgroups if len(H) == 12)
assert closure(list(listed3)) == A4
four_cycles = [p for p in S4 if cycle_type(p) == (4,)]
assert all(order(mul(a, b)) != 4 for a in four_cycles for b in four_cycles)
assert all(sign(p) == -1 for p in four_cycles)
assert mul(P("(1 4)"), P("(1 3)"), P("(1 2)")) == P("(1 2 3 4)")
assert mul(P("(1 2 3 4)"), P("(1 2 3 4)")) == P("(1 3)(2 4)")
assert mul(P("(1 2 3 4)"), P("(1 2 4 3)")) == P("(1 3 2)")
assert {order(p) for p in A4} == {1, 2, 3}
done("x.grp.zoo.symmetric-group-s4.05")
# Exercise 6 (subgroups of order 6 as listed)
assert stab_point(4) == frozenset(P(x) for x in ("e", "(1 2 3)", "(1 3 2)", "(1 2)", "(1 3)", "(2 3)"))
for H in six:
    x = [i for i in (1, 2, 3, 4) if all(h[i - 1] == i for h in H)][0]
    assert {h for h in H if cycle_type(h) == (2, 1, 1)} == {p for p in S4 if cycle_type(p) == (2, 1, 1) and p[x - 1] == x}
for c in listed3:
    x = [i for i in (1, 2, 3, 4) if c[i - 1] == i][0]
    for dd in (v1, v2, v3):
        cc = conj(dd, c)
        assert cc not in (c, inv(c)) and cc[dd[x - 1] - 1] == dd[x - 1]
done("x.grp.zoo.symmetric-group-s4.06")
# Exercise 7
Kx = closure([v3])
assert is_normal(Kx, V) and is_normal(V) and not is_normal(Kx)
assert conj(P("(1 3)"), v3) == v1 and conj(P("(1 2 3)"), v3) == v1 and not is_normal(Kx, A4)
answers7 = {(H, Kk) for H in subgroups for Kk in subgroups
            if Kk <= H and is_normal(Kk, H) and is_normal(H) and not is_normal(Kk)}
assert answers7 == {(V, closure([v])) for v in (v1, v2, v3)}
in_A4 = [H for H in subgroups if H <= A4]
assert sorted(len(H) for H in in_A4) == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12]
assert [H for H in in_A4 if is_normal(H, A4)] == [H for H in in_A4 if is_normal(H)] and \
    sorted(len(H) for H in in_A4 if is_normal(H, A4)) == [1, 4, 12]
for c in listed3:
    x = [i for i in (1, 2, 3, 4) if c[i - 1] == i][0]
    assert all(conj(v, c) not in closure([c]) and conj(v, c)[v[x - 1] - 1] == v[x - 1] for v in (v1, v2, v3))
done("x.grp.zoo.symmetric-group-s4.07")
# Exercise 8
assert theta(half_edge) == P("(1 2)") and det3(half_edge) == 1
assert mv(half_edge, (0, 1, 1)) == (0, 1, 1)
x_half = from_map(lambda x, y, z: (x, -y, -z))
assert theta(x_half) == P("(1 2)(3 4)") and [m for m in R if theta(m) == P("(1 2)(3 4)")] == [x_half]
done("x.grp.zoo.symmetric-group-s4.08")
# Exercise 9
def normaliser(H):
    return frozenset(g for g in S4 if conj_sub(g, H) == H)


assert normaliser(closure([P("(1 2 3)")])) == stab_point(4)
assert len({conj_sub(g, closure([P("(1 2 3)")])) for g in S4}) == 4
assert normaliser(C4) == P_k[2] == frozenset(P(x) for x in ("e", "(1 4)(2 3)", "(2 4)(1 3)", "(3 4)(1 2)", "(1 3)", "(2 4)", "(1 2 3 4)", "(1 4 3 2)"))
assert len({conj_sub(g, C4) for g in S4}) == 3
done("x.grp.zoo.symmetric-group-s4.09")
# Exercise 10: line F is false (commutators are even); the remark after G (every element of A_4 is a commutator in S_4)
assert all(sign(c) == 1 for c in commutators) and not any(cycle_type(c) == (2, 1, 1) for c in commutators)
assert commutators == set(A4)
# each line may use only lines before it: D needs C; E needs A, B and D; A, B, C need nothing
needs10 = {"A": set(), "B": set(), "C": set(), "D": {"C"}, "E": {"A", "B", "D"}}
valid10 = [o for o in permutations("ABCDE") if all(needs10[l] <= set(o[:o.index(l)]) for l in o)]
assert len(valid10) == 12 and tuple("BACDE") in valid10 and tuple("ACDBE") in valid10
assert set(valid10) == {o for o in permutations("ABCDE") if o[-1] == "E" and o.index("C") < o.index("D")}
done("x.grp.zoo.symmetric-group-s4.10")
# Exercise 11
assert [n for n in (1, 3) if n % 2 == 1 and 3 % n == 0] == [1, 3] and len(eights) == 3
assert conj(P("(2 3)"), P("(1 2)")) == P("(1 3)") and P("(1 3)") not in P_k[3]
assert sorted(len(H) for H in normal_subs) == [1, 4, 12, 24]
done("x.grp.zoo.symmetric-group-s4.11")


# Exercise 12 and 15: homomorphisms by brute force over images of two generators
def homs(gens, G_elts, H_elts, n_src, n_tgt):
    """All homomorphisms from <gens> (= G_elts) to H_elts, as dicts, found by extending along words."""
    out = []
    for imgs in product(H_elts, repeat=len(gens)):
        f = {ident(n_src): ident(n_tgt)}
        frontier = [ident(n_src)]
        ok = True
        while frontier and ok:
            x = frontier.pop()
            for g, gi in zip(gens, imgs):
                y, fy = mul(g, x), mul(gi, f[x])
                if y in f:
                    if f[y] != fy:
                        ok = False
                        break
                else:
                    f[y] = fy
                    frontier.append(y)
        if ok and len(f) == len(G_elts):
            out.append(f)
    return out


S3 = S(3)
H43 = homs([P("(1 2)"), P("(1 2 3 4)")], S4, S3, 4, 3)
assert len(H43) == 10
assert all(all(f[mul(a, b)] == mul(f[a], f[b]) for a in S4 for b in S4) for f in H43)
assert sum(len(set(f.values())) == 6 for f in H43) == 6
kernel_sizes = sorted(sum(f[g] == ident(3) for g in S4) for f in H43)
assert kernel_sizes == [4] * 6 + [12] * 3 + [24]
done("x.grp.zoo.symmetric-group-s4.12")
# Exercise 13: SL_2(F_3)
SL = [(a, b, c, dd) for a, b, c, dd in product(range(3), repeat=4) if (a * dd - b * c) % 3 == 1]
assert len(SL) == 24


def m2(x, y):
    a, b, c, dd = x
    e_, f_, g_, h_ = y
    return ((a * e_ + b * g_) % 3, (a * f_ + b * h_) % 3, (c * e_ + dd * g_) % 3, (c * f_ + dd * h_) % 3)


I2 = (1, 0, 0, 1)


def m2order(x):
    k, q = 1, x
    while q != I2:
        q, k = m2(x, q), k + 1
    return k


assert [x for x in SL if m2order(x) == 2] == [(2, 0, 0, 2)]
assert sum(m2order(x) == 3 for x in SL) == 8
assert [x for x in SL if all(m2(x, y) == m2(y, x) for y in SL)] == [I2, (2, 0, 0, 2)]
done("x.grp.zoo.symmetric-group-s4.13")
# Exercise 15
S5 = S(5)
H54 = homs([P("(1 2)", 5), P("(1 2 3 4 5)", 5)], S5, S4, 5, 4)
A5 = [p for p in S5 if sign(p) == 1]
assert len(H54) == 1 + 9 and all(all(f[a] == E for a in A5) for f in H54)  # trivial, and sign onto each <involution>
assert all(len(set(f.values())) <= 2 for f in H54)
S6 = S(6)
pairings6 = set()
for perm in permutations(range(1, 7)):
    pairings6.add(frozenset(frozenset(perm[i:i + 2]) for i in (0, 2, 4)))
triples6 = {frozenset({frozenset(c), frozenset(set(range(1, 7)) - set(c))}) for c in combinations(range(1, 7), 3)}
assert len(pairings6) == 15 and len(triples6) == 10
for X in (pairings6, triples6):
    ker = [g for g in S6 if all(frozenset(frozenset(g[i - 1] for i in b) for b in x) == x for x in X)]
    assert ker == [ident(6)]
c6 = P("(1 2 3)", 6)
sp = frozenset({frozenset({1, 2}), frozenset({3, 4}), frozenset({5, 6})})
assert frozenset(frozenset(c6[i - 1] for i in b) for b in sp) == frozenset({frozenset({2, 3}), frozenset({1, 4}), frozenset({5, 6})})
tr = frozenset({frozenset({1, 2, 4}), frozenset({3, 5, 6})})
assert frozenset(frozenset(c6[i - 1] for i in b) for b in tr) == frozenset({frozenset({2, 3, 4}), frozenset({1, 5, 6})})
assert 15 == 5 * 3 * 1 and factorial(4) < factorial(5)
done("x.grp.zoo.symmetric-group-s4.15")
