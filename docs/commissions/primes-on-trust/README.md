# What was taken on trust about primes

Commission of 28 December 2026. Written by Opus 5.6.

The treatise on the primes told several theorems without a proof. This commission proves them, from entries that the library has.

## The chain

| Claim | Entry | Rests on |
|---|---|---|
| π(x) − li(x) changes its sign for ever (Littlewood, 1914) | `nt.oscillation.littlewood` | `landau-integral`, `all-zeros`, `returning-waves`, `one-sided` in the same cluster |
| Riemann's formula for π(x), the drift √x/ln x, the waves | `nt.explicit.prime-count` | `nt.explicit.formula` |
| Each class prime to q has its equal share of the primes | `nt.progressions.prime-number-theorem` | `nt.progressions.line-one`, `ana.tauberian.dirichlet-series` |
| L(1, χ) is the product over the primes in their order | `nt.progressions.product-in-order` | `nt.analytic.l-one` |
| The Riemann hypothesis and the sums of the Möbius function (Littlewood, 1912) | `nt.explicit.mobius-sums` | `nt.explicit.zeros`, `nt.explicit.perron` |

## Where the text goes its own way

- Littlewood's theorem is usually proved with the explicit formula and with Dirichlet's theorem on simultaneous approximation (A. E. Ingham, *The distribution of prime numbers*, chapter V). Here neither is used. The plan is that of A. E. Ingham, *On two conjectures in the theory of numbers*, Amer. J. Math. 64 (1942), 313–319: a theorem on Laplace integrals of functions with a bound on one side. He finds the place with Kronecker's theorem. Here a nonnegative weight, a mean of squares, takes its place.
- That the waves have no common bound near the start comes from the partial fractions of ζ′/ζ on the real line: the trivial zeros force the sum over the others to grow like ½ ln s.
- Riemann's formula is obtained by integrating the formulas for Σ Λ(n) n^(−y) over y, which gives the constant −ln 2 as ln |ζ(0)|.
- The entries prove no rate. Littlewood's factor ln ln ln x is named as history only.

## Sources

- J. E. Littlewood, *Sur la distribution des nombres premiers*, C. R. Acad. Sci. Paris 158 (1914), 1869–1872.
- J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018), 1991–2009: π(x) < li(x) for 2 ≤ x ≤ 10^19.
- K. F. Chao, R. Plymen, *A new bound for the smallest x with π(x) > li(x)*, Int. J. Number Theory 6 (2010): an x below 1.3984 · 10^316.

## What was computed

`library/evidence/replays/primes-on-trust.py` counts the primes up to 10^7, compares with li, and tests the partial fractions and Riemann's formula with computed zeros. These are checks of the text, not proofs.
