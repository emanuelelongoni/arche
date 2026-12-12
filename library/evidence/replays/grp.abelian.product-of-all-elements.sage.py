"""Replay the product formula for abelian groups of orders 1 through 64."""

from itertools import product
from math import prod

from sage.all import AbelianGroup, Partitions, factor


def cyclic_factor_orders(order):
    # A partition of each prime exponent determines the cyclic factors of
    # that primary component. Combining the partitions gives each type once.
    primary_types = [
        [tuple(prime**part for part in partition) for partition in Partitions(exponent)]
        for prime, exponent in factor(order)
    ]
    for primary_factors in product(*primary_types):
        yield tuple(modulus for factors in primary_factors for modulus in factors)


def main():
    for order in range(1, 65):
        checked = 0
        for moduli in cyclic_factor_orders(order):
            group = AbelianGroup(list(moduli))
            identity = group.one()
            elements = group.list()
            assert len(set(elements)) == len(elements) == order, (order, moduli)

            involutions = [element for element in elements if element.order() == 2]
            total = prod(elements, start=identity)
            assert total == prod(involutions, start=identity), (order, moduli)
            if not involutions:
                assert total == identity, (order, moduli)
            checked += 1
        assert checked > 0, order
        print(f"Order {order}: {checked} abelian isomorphism types checked")


if __name__ == "__main__":
    main()
