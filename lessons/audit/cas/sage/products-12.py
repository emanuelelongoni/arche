"""Check action orbits and invariants in the semidirect isomorphism lesson."""

from collections import Counter

from sage.all import GF, GL, ZZ, diagonal_matrix, gcd, identity_matrix, matrix


def prime_subgroup_classes(p, q):
    field = GF(p)
    identity = identity_matrix(field, 2)
    subgroups_by_trace = Counter()
    for group_element in GL(2, field):
        element = group_element.matrix()
        if element == identity or element**q != identity:
            continue
        # A nonidentity generator has separable minimal polynomial.
        # Its characteristic polynomial determines its conjugacy class.
        signature = tuple(
            sorted(
                (int(power.trace()), int(power.determinant()))
                for power in (element**i for i in range(1, q))
            )
        )
        subgroups_by_trace[signature] += 1
    assert all(n % (q - 1) == 0 for n in subgroups_by_trace.values())
    return len(subgroups_by_trace)


for p, q, expected in [(2, 3, 1), (3, 2, 2), (5, 3, 1), (7, 3, 3), (11, 5, 4), (13, 7, 1)]:
    assert prime_subgroup_classes(p, q) == expected

identity = identity_matrix(ZZ, 2)
for action, expected in [
    (diagonal_matrix(ZZ, [1, -1]), 2),
    (matrix(ZZ, [[0, 1], [1, 0]]), 1),
    (-identity, 4),
]:
    kernel = (identity + action).right_kernel()
    image = (identity - action).column_module()
    assert kernel.index_in_saturation() == 1
    assert image.saturation() == kernel
    assert image.index_in_saturation() == expected

for n in range(1, 501):
    roots = [a for a in range(n) if (a*a - 1) % n == 0]
    signatures = {(gcd(n, a - 1), gcd(n, a + 1)) for a in roots}
    assert len(roots) == len(signatures)

print("Prime-action classes, integral lattice indices and modular signatures verified.")
