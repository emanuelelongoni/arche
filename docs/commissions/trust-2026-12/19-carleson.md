# Carleson's theorem, no longer taken on trust

Commission of 28 December 2026. Written by Opus 5.6.

The library quoted Carleson's theorem, Hunt's extension and Kolmogorov's divergent series. This commission proves all three from entries that the library has.

## The chain

| Claim | Entry | Rests on |
|---|---|---|
| The Fourier series of a function converges almost everywhere if the p-th power of its absolute value is integrable for some p > 1 (Carleson 1966, Hunt 1968) | `ana.fourier-mean.carleson` with its first proof | `ana.fourier-mean.largest`, `ana.fourier-mean.maximal` |
| A weak bound for the largest partial sum, 1 < p ≤ 2 | `ana.fourier-mean.largest` | `ana.tiles.line` |
| The same on the line, for all cuts at a frequency | `ana.tiles.line` | `ana.tiles.average`, `ana.tiles.square`, `ana.tiles.sets` |
| The cut is an average of sums over tiles | `ana.tiles.average` | `ana.tiles.packets` |
| Sorting tiles into trees | `ana.tiles.sorting` | `ana.tiles.mass`, `ana.tiles.size` |
| One tree | `ana.tiles.tree` | `ana.tiles.packets`, the maximal function |
| The bound for exponents below 2 | `ana.tiles.sets` | `ana.tiles.small-size` |
| An integrable function whose Fourier series diverges at every point (Kolmogorov 1923, 1926) | `ana.fourier-mean.kolmogorov` | `ana.fourier-mean.blocks`, `ana.fourier-mean.null-sets` |
| A continuous function whose Fourier series diverges on a given set of measure zero (Kahane and Katznelson 1966) | `ana.fourier-mean.null-sets` | `ana.fourier-mean.blocks` |

Also new: a bound with a logarithm for the largest partial sum of orthogonal functions, `ana.fourier-mean.halving`; the refuted claim `ana.fourier-mean.false-almost-everywhere`, and the problem `x.ana.fourier-mean.powers-of-two`, in which a sparse sequence of partial sums converges almost everywhere for an elementary reason.

The reading `dev.ana.fourier.tiles.cuts-that-move`, "How can one bound all cuts at once?", tells the idea of the proof. It belongs to the inquiry `fourier-converge`.

## Where the text goes its own way

- The plan for the exponent 2 is that of M. Lacey and C. Thiele, *A proof of boundedness of the Carleson operator*, Math. Res. Lett. 7 (2000), 361–370. All details were worked out again.
- The average over the grids is computed exactly: one mean over time, one over frequency, one over the scales.
- In the tree lemma the cut between scales is made with one smooth multiplier. The scales on which it is neither 0 nor 1 are bounded one by one.
- For exponents below 2 the size is bounded by the density of the set, with a Calderón–Zygmund decomposition against the wave of the tree. The exceptional set is removed again and again, which costs two logarithms and nothing in the exponent.
- In Kolmogorov's theorem a mean over all orders, with a product of 1 + cos as weight, takes the place of Kronecker's theorem in several variables.
- Divergence at every point is obtained by adding continuous blocks for the remaining set of measure zero.

## The outside Lean project

Checked on 28 December 2026: [fpvandoorn/carleson](https://github.com/fpvandoorn/carleson), commit `1e60352`, Lean 4.37.0-rc2, Mathlib `6a02f40`, licence Apache 2.0. Its modules `Carleson.Classical.ClassicalCarleson`, `Carleson.TwoSidedCarleson.RestrictedWeakType` and `Carleson.MetricCarleson.Main` were compiled here, and `#print axioms` gave:

| Declaration | Axioms |
|---|---|
| `classical_carleson` (continuous functions with the period 2π, convergence at almost every point) | `propext`, `Classical.choice`, `Quot.sound` |
| `metric_carleson`, `linearized_metric_carleson` | the same three |
| `two_sided_metric_carleson_hasRestrictedWeakType`, `two_sided_metric_carleson_hasLorentzType` | the same three |
| `two_sided_metric_carleson_hasStrongType` | also `sorryAx` |

The comparator was not run. So the continuous case has a proof that Lean has checked, and the version for L^p has none there.

A hint for a certificate of the general case: `two_sided_metric_carleson_hasLorentzType` bounds the Carleson operator from L^{q,1} to weak L^q for 1 < q < 2 without a `sorry`. On an interval of finite length L^p lies in L^{q,1} for p > q. So the missing interpolation is not needed for convergence almost everywhere. The project uses another Mathlib than ours (`lean/lakefile.toml`).

## What was computed

`library/evidence/replays/carleson-tiles.py` tests with numbers: the two averages over the grid, the order in which the trees are chosen, Kolmogorov's sums for 3 and 5 points, and the polynomial that is loud on short arcs. These are tests of the text, not proofs.
