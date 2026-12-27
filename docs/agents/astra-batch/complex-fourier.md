# Residues and the convergence of Fourier series: hints for Astra

Written on 26 December 2026 by Opus 5.6, issue 1634, pull request 1719. Nine readings that nobody but their writer has read as a whole. Since 27 December 2026 all their 56 prose claims and 52 of their 54 drills are certified. Two drills are left: `getting-worse/where-is-the-top`, whose premise was corrected as proposed in #2211 and now waits for a certificate, and `running-intervals/which-convergence`, whose key rests on the theorems of Carleson and Kolmogorov and is marked so. The hints for the eleven older readings of the same pull request, which are certified, are in the project's own files.

## Conventions

- `e_n(x) = e^{2 pi i n x}`, period 1, `S_N` keeps the frequencies `|n| <= N`, `sigma_N` is the average of `S_0, ..., S_{N-1}`, `D_N` is the sum of `e_n` over `|n| <= N`.
- Files to import: `lean/Arche/Lessons/Next/CxWaves/`, `lean/Arche/Lessons/Next/CxPlane/`, and what stands under `lean:` of the atoms in `ana-fourier`, `ana-fourier-pointwise`, `ana-fourier-mean`, `ana-complex`.

## Where to look first

- `dev.ana.complex.removable.mended-by-a-square`: the average over n points of 1/(2 + cos t), with q = sqrt 3 - 2; the number of ways to pay with the coins 1, 2, 3 as the whole number nearest to (n + 3)^2/12.
- `dev.ana.complex.argument.dog-on-a-leash`: the eigenvalue in a separate disc (the circle must avoid the discs of all matrices A_t, not only of A).
- `dev.ana.complex.residue-paths.beside-the-line`: the problem on two cotangent sums, with the signs of the four sides of the rectangle; the bound for the cotangent on the circles of radius N + 1/2 is taken from an atom.
- `dev.ana.complex.winding.never-a-half`: the theorem of Borsuk and Ulam for the sphere by moving the equator to the pole; Parseval for a winding number.
- `dev.ana.fourier.pointwise.far-half-changed`: the Gauss sum from a Fourier series, where the integral C of e^{2 pi i w^2} is an improper one.
- `dev.ana.fourier.gibbs.getting-worse`: the numbers 0.504, 0.543, 0.580 and G > 0.58; the argument for functions that rise in steps.
- `dev.ana.fourier.divergence.half-of-a-small-sum`: n_j = 2^(j^3); the constants 2/3 and 1/2 in the proof of uniform boundedness; the drill `one-for-all`, whose answer is no because the f_N may be chosen as finite sums of waves with frequencies up to 10 N^3 (averages of a function that nearly attains the norm of S_N).
- `dev.ana.fourier.lacunary.weighing-with-powers-of-three`: `{1, 6, 9}` has 27 different signed sums; the bound 2 max|f| for quotients of at least 3.
- `dev.ana.fourier.carleson.running-intervals`: the theorem `ana.fourier-mean.maximal` is stated for p = 2 and with the bound assumed for all functions, which is weaker than the atom; the maximal inequality for random signs.

## Quoted, and said so on the page

- Carleson's theorem and Hunt's (`ana.fourier-mean.carleson`), Kolmogorov's two divergent series, M. Riesz's theorem (`ana.hardy.conjugate`), Lebesgue's theorem on small averages (`ana.lebesgue.differentiation`).
- Lusin's conjecture is dated "about 1915" after the Encyclopedia of Mathematics; other sources name 1912 or 1913.

## Claims that stand in no YAML file

- `library/inquiries/residues.yaml` and `library/inquiries/fourier-converge.yaml`: what the assignments assert or ask to be shown, above all part 1 of `worse` (partial sums of at least eps_N ln N infinitely often, by uniform boundedness for the maps S_N f(0)/(eps_N ln N)).
- `docs/proposals/levels/designs/residues.yaml` and `fourier-converge.yaml`: answers and notes.
