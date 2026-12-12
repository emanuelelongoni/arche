"""Finite checks for conjugacy, tori and invertibility in the linear cluster."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import lcm

from sage.all import GF, MatrixSpace, Zmod, diagonal_matrix, matrix, vector
from sage.version import version


def frozen(a):
    a.set_immutable()
    return a


def char_data(a):
    return a.trace(), a.det()


def check_gl2(q):
    field = GF(q, "z")
    p = int(field.characteristic())
    space = MatrixSpace(field, 2)
    identity = frozen(space.one())
    unipotent = frozen(space([1, 1, 0, 1]))
    group = {}
    for entries in product(field, repeat=4):
        a = space(entries)
        if a.det():
            group[frozen(a)] = a.inverse()
    group_order = q * (q - 1) * (q * q - 1)
    assert len(group) == group_order

    def normaliser_of_cyclic(torus, generator):
        # A conjugate generator in the subgroup generates it by equality of orders.
        return {h for h, inv in group.items() if frozen(h * generator * inv) in torus}

    diagonal = {g for g in group if not g[0, 1] and not g[1, 0]}
    if q == 2:
        assert diagonal == {identity}
        assert len(normaliser_of_cyclic(diagonal, identity)) == 6

    base_vectors = [vector(field, entries) for entries in product(field, repeat=2)
                    if any(entries)]
    unseen = set(group)
    label_to_class = {}
    counts = Counter()
    orders = Counter()
    class_orders = {}
    split_checked = False
    expected = {
        "scalar": (q - 1, 1, group_order),
        "repeated": (q - 1, q * q - 1, q * (q - 1)),
        "split": ((q - 1) * (q - 2) // 2, q * (q + 1), (q - 1) ** 2),
        "irreducible": (q * (q - 1) // 2, q * (q - 1), q * q - 1),
    }
    while unseen:
        g = next(iter(unseen))
        conjugates = set()
        centraliser = set()
        for h, inv in group.items():
            hg = h * g
            if hg == g * h:
                centraliser.add(h)
            conjugates.add(frozen(hg * inv))
        assert conjugates <= unseen
        unseen.difference_update(conjugates)
        s, d = char_data(g)
        roots = [a for a in field if a * a - s * a + d == 0]
        scalar = g[0, 0] == g[1, 1] and not g[0, 1] and not g[1, 0]
        order = int(g.multiplicative_order())
        assert all(char_data(h) == (s, d) for h in conjugates)
        if scalar:
            kind = "scalar"
            assert conjugates == {g}
            assert order == g[0, 0].multiplicative_order()
        else:
            assert (s, d) not in label_to_class
            label_to_class[s, d] = conjugates
            polynomial_matrices = set()
            for alpha, beta in product(field, repeat=2):
                a = alpha * identity + beta * g
                determinant = alpha**2 + s * alpha * beta + d * beta**2
                assert a.det() == determinant
                if determinant:
                    polynomial_matrices.add(frozen(a))
            assert polynomial_matrices == centraliser
            assert len(centraliser) == q*q - 1 - len(roots) * (q - 1)
            if len(roots) == 1:
                kind = "repeated"
                a = roots[0]
                assert frozen(space([a, 1, 0, a])) in conjugates
                assert order == p * a.multiplicative_order()
                assert p * (q - 1) % order == 0 and (q*q - 1) % order != 0
            elif len(roots) == 2:
                kind = "split"
                a, b = roots
                diagonal_g = frozen(diagonal_matrix(field, [a, b]))
                assert diagonal_g in conjugates
                assert order == lcm(int(a.multiplicative_order()), int(b.multiplicative_order()))
                assert (q - 1) % order == 0
                if not split_checked:
                    change = next(h for h, inv in group.items() if h * diagonal_g * inv == g)
                    inv = group[change]
                    assert centraliser == {frozen(change * t * inv) for t in diagonal}
                    monomial = diagonal | {h for h in group if not h[0, 0] and not h[1, 1]}
                    normaliser = {h for h, h_inv in group.items()
                                  if all(frozen(h * t * h_inv) in centraliser for t in centraliser)}
                    assert normaliser == {frozen(change * t * inv) for t in monomial}
                    assert len(normaliser) == 2 * len(centraliser)
                    split_checked = True
            else:
                kind = "irreducible"
                assert not roots
                assert frozen(space([0, -d, 1, s])) in conjugates
                assert (q*q - 1) % order == 0 and (q - 1) % order != 0
                generator = next(t for t in centraliser if t.multiplicative_order() == q*q - 1)
                assert {frozen(generator**k) for k in range(q*q - 1)} == centraliser
                # A bijective orbit map at one point implies regularity on the entire orbit.
                orbit = {tuple(t * base_vectors[0]) for t in centraliser}
                assert orbit == set(map(tuple, base_vectors))
                frobenius = frozen(g**q)
                assert frobenius != g and frobenius in centraliser
                assert char_data(frobenius) == (s, d)
                normaliser = normaliser_of_cyclic(centraliser, generator)
                assert len(normaliser) == 2 * (q*q - 1)
                conjugator = next(h for h, inv in group.items() if h * g * inv == frobenius)
                inv = group[conjugator]
                assert normaliser == centraliser | {frozen(conjugator * t) for t in centraliser}
                assert all(conjugator * t * inv == t**q for t in centraliser)

        counts[kind] += 1
        orders[kind, order] += 1
        class_orders[kind, s, d] = order
        assert (len(conjugates), len(centraliser)) == expected[kind][1:]
        assert (q*q - 1) % order == 0 or (p * (q - 1)) % order == 0

    assert split_checked == (q >= 3)
    assert sum(counts.values()) == q*q - 1
    assert all(counts[kind] == values[0] for kind, values in expected.items())
    assert set(label_to_class) == {(s, d) for s, d in product(field, repeat=2) if d}
    for (s, d), conjugates in label_to_class.items():
        assert frozen(space([0, -d, 1, s])) in conjugates
    for a in field:
        if a:
            scalar_g = frozen(a * identity)
            jordan_g = frozen(a * unipotent)
            assert char_data(scalar_g) == char_data(jordan_g) == (2*a, a*a)
            assert jordan_g != scalar_g and scalar_g not in label_to_class[2*a, a*a]
            assert jordan_g in label_to_class[2*a, a*a]
            difference = jordan_g - scalar_g
            assert difference != space.zero() and difference**2 == space.zero()

    exponent = lcm(*(order for _, order in orders))
    assert exponent == p * (q*q - 1)
    assert p in {order for _, order in orders}
    assert q*q - 1 in {order for _, order in orders}
    assert all(order != exponent for _, order in orders)

    rows = {
        2: (6, (1, 1), (1, 3), (0, 0), (1, 2), 3, 6),
        3: (48, (2, 1), (2, 8), (1, 12), (3, 6), 8, 24),
        4: (180, (3, 1), (3, 15), (3, 20), (6, 12), 15, 30),
    }
    if q in rows:
        actual_row = tuple((counts[kind], values[1] if counts[kind] else 0)
                           for kind, values in expected.items())
        assert (len(group), *actual_row, sum(counts.values()), exponent) == rows[q]
    if q == 2:
        assert class_orders == {
            ("scalar", field(0), field(1)): 1,
            ("repeated", field(0), field(1)): 2,
            ("irreducible", field(1), field(1)): 3,
        }
        # The action on all three nonzero vectors identifies GL_2(F_2) with S_3.
        assert len({tuple(tuple(g * v) for v in base_vectors) for g in group}) == 6
    if q == 3:
        assert class_orders == {
            ("scalar", field(2), field(1)): 1,
            ("scalar", field(1), field(1)): 2,
            ("repeated", field(2), field(1)): 3,
            ("repeated", field(1), field(1)): 6,
            ("split", field(0), field(2)): 2,
            ("irreducible", field(0), field(1)): 4,
            ("irreducible", field(1), field(2)): 8,
            ("irreducible", field(2), field(2)): 8,
        }
        assert [expected[kind][2] for kind in expected] == [48, 6, 4, 8]
    if q == 4:
        assert sorted(order for (kind, _, _), order in class_orders.items()
                      if kind == "repeated") == [2, 6, 6]

    print(f"GL_2(F_{q}): {len(group)} elements, {sum(counts.values())} classes, "
          f"exponent {exponent}; class counts {dict((kind, counts[kind]) for kind in expected)}; "
          "centralisers, normalisers, orders and counterexamples passed", flush=True)


def check_singer(q, n):
    base = GF(q, "z")
    extension = GF(q**n, "w")
    embedding = base.embeddings(extension)[0]
    coordinates, basis_to_field, field_to_basis = extension.vector_space(
        base=embedding, map=True)
    assert coordinates.dimension() == n
    basis = [basis_to_field(v) for v in coordinates.basis()]
    nonzero = [a for a in extension if a]
    matrices = {a: frozen(matrix(base, [field_to_basis(a*b) for b in basis]).transpose())
                for a in nonzero}
    subgroup = set(matrices.values())
    assert len(subgroup) == q**n - 1
    assert all(g.det() for g in subgroup)
    primitive = extension.multiplicative_generator()
    generator = matrices[primitive]
    # Check the multiplication rule along a generator and enumerate its powers.
    assert all(generator * matrices[a] == matrices[primitive*a] for a in nonzero)
    assert {frozen(generator**k) for k in range(q**n - 1)} == subgroup
    first = coordinates.basis()[0]
    assert {tuple(g * first) for g in subgroup} == {tuple(v) for v in coordinates if v}
    print(f"Singer (q={q}, n={n}): cyclic group and regular orbit of size {len(subgroup)}",
          flush=True)


@lru_cache(maxsize=None)
def invertible_mod_prime(p, n, entries):
    # Independent of the determinant: the columns must span the reduced vector space.
    span = {tuple([0] * n)}
    for j in range(n):
        column = entries[j::n]
        span = {tuple((x + a*y) % p for x, y in zip(v, column))
                for v in span for a in range(p)}
        if len(span) < p**(j + 1):
            return False
    return True


def check_ring(modulus, n, primes):
    ring = Zmod(modulus)
    space = MatrixSpace(ring, n)
    identity = space.one()
    invertibles = 0
    for entries in product(range(modulus), repeat=n*n):
        a = space(entries)
        # An inverse reduces to an inverse modulo every p | modulus.
        # Conversely inverses modulo p lift to p^e: correct a lifted inverse
        # by a finite geometric series in its error, which is nilpotent modulo p^e.
        # The Chinese remainder theorem then assembles the prime-power inverses.
        invertible = all(invertible_mod_prime(p, n, tuple(x % p for x in entries))
                         for p in primes)
        determinant = a.det()
        assert invertible == determinant.is_unit()
        if invertible:
            inverse = determinant**-1 * a.adjugate()
            assert a * inverse == identity and inverse * a == identity
            invertibles += 1
    print(f"M_{n}(Z/{modulus}): all {modulus**(n*n)} matrices checked, "
          f"{invertibles} two-sided inverses verified", flush=True)


if __name__ == "__main__":
    print(f"Sage {version}", flush=True)
    for q in (2, 3, 4, 5, 7, 8, 9):
        check_gl2(q)
    for q, n in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (4, 2), (5, 2), (4, 3)):
        check_singer(q, n)
    for modulus, n, primes in ((4, 2, (2,)), (6, 2, (2, 3)), (8, 2, (2,)),
                                (9, 2, (3,)), (4, 3, (2,))):
        check_ring(modulus, n, primes)
