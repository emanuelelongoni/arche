from itertools import product

from sage.version import version


print(f"Sage {version}", flush=True)
for n in range(7):
    for p in range(5):
        maps_checked = uniform_maps = 0
        for values in product(range(p), repeat=n):
            maps_checked += 1
            fibres = {y: [] for y in set(values)}
            for x, y in enumerate(values):
                fibres[y].append(x)
            sizes = {len(fibre) for fibre in fibres.values()}
            if len(sizes) > 1:
                continue
            uniform_maps += 1
            # For the empty map, the hypothesis holds for every m. Both
            # sides and the target product are empty independently of m.
            if not fibres:
                assert n == 0
                continue
            (m,) = sizes
            assert n == m * len(fibres)
            positions = {x: i for fibre in fibres.values() for i, x in enumerate(fibre)}
            pairs = [(y, positions[x]) for x, y in enumerate(values)]
            assert len(set(pairs)) == n
            assert set(pairs) == set(product(fibres, range(m)))
        assert maps_checked == p**n
        print(f"n={n}, p={p}: {maps_checked} maps, {uniform_maps} uniform", flush=True)
