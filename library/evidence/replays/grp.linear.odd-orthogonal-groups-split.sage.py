"""Finite signed permutation groups and rational commutants only."""
from itertools import combinations, permutations, product
from sage.all import QQ, MatrixSpace, matrix, vector, factorial


def frozen(a):
    a.set_immutable()
    return a


def centre(group):
    return {a for a in group if all(a*b == b*a for b in group)}


def check(n):
    M = MatrixSpace(QQ, n)
    I = M.one()
    signs = {frozen(I), frozen(-I)}
    B = set()
    for p in permutations(range(n)):
        for s in product((-1, 1), repeat=n):
            a = M(0).__copy__()
            for j in range(n):
                a[p[j], j] = s[j]
            B.add(frozen(a))
    H = {a for a in B if a.det() == 1}
    assert len(B) == 2**n * factorial(n) == 2*len(H)
    Z, W = centre(B), centre(H)
    assert Z == signs
    assert W == (H if n == 2 else {I} if n % 2 else signs)
    # H is a determinant kernel and Z is central, so both are normal.
    internal = H & Z == {I} and {frozen(a*b) for a in H for b in Z} == B
    assert internal == bool(n % 2)
    if n == 2:
        assert W == H and Z != B
    elif n % 2 == 0:
        assert len(Z) != 2*len(W)

    D, E, R = [], [], []
    for i in range(n):
        d = I.__copy__()
        d[i, i] = -1
        D.append(frozen(d))
    for i, j in combinations(range(n), 2):
        E.append(frozen(D[i]*D[j]))
        r = I.__copy__()
        r[i, i] = r[j, j] = 0
        r[j, i], r[i, j] = 1, -1
        R.append(frozen(r))  # reverse orientation gives its inverse
    assert set(D) <= B - H and set(E + R) <= H

    V = QQ**(n*n)

    def commutant(tests):
        rows = [row for t in tests for row in
                matrix(QQ, [(x*t-t*x).list() for x in M.basis()]).columns()]
        return matrix(QQ, len(rows), n*n, rows).right_kernel()

    diagonal = V.span([vector((I-d).list()) for d in D])
    scalars = V.span([vector(I.list())])
    assert commutant(D) == diagonal
    assert commutant(E) == (diagonal if n >= 3 else V)
    assert commutant(D + R) == scalars
    both = commutant(E + R)
    if n == 2:  # Step 1(b) excludes this plane: E consists of -I alone.
        assert both == V.span([vector(I.list()), vector(R[0].list())])
        assert both.dimension() == 2
    else:
        assert both == scalars
    print(f"n={n} orders={len(B)},{len(H)} centres={len(Z)},{len(W)} "
          f"internal={internal} dim comm(double signs,turns)={both.dimension()}")


for dimension in range(1, 6):
    check(dimension)
