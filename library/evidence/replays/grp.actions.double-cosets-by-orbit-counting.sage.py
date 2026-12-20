"""Enumerate double cosets and compare both counts over all subgroup pairs."""
from itertools import product

from sage.all import AlternatingGroup, DihedralGroup, QuaternionGroup, SymmetricGroup


def check_group(name, group):
    elements = set(group)
    subgroups = [set(subgroup) for subgroup in group.subgroups()]
    for H, K in product(subgroups, repeat=2):
        remaining = elements.copy()
        double_cosets = 0
        while remaining:
            g = next(iter(remaining))
            remaining.difference_update(h * g * k for h, k in product(H, K))
            double_cosets += 1

        remaining = elements.copy()
        cosets = []
        while remaining:
            g = next(iter(remaining))
            coset = {g * k for k in K}
            cosets.append(coset)
            remaining.difference_update(coset)

        pair_count = 0
        fixed_total = 0
        for h in H:
            fixed = 0
            for coset in cosets:
                is_fixed = {h * g for g in coset} == coset
                assert all((~g * h * g in K) == is_fixed for g in coset)
                fixed += is_fixed
            representatives = sum(~g * h * g in K for g in elements)
            assert representatives == fixed * len(K)
            fixed_total += fixed
            pair_count += representatives
        assert double_cosets * len(H) == fixed_total
        assert double_cosets * len(H) * len(K) == pair_count
    print(f"{name}: {len(subgroups)**2} subgroup pairs checked")


if __name__ == "__main__":
    for name, group in [
        ("S_3", SymmetricGroup(3)), ("D_4", DihedralGroup(4)),
        ("Q_8", QuaternionGroup()), ("A_4", AlternatingGroup(4)),
        ("S_4", SymmetricGroup(4)),
    ]:
        check_group(name, group)
