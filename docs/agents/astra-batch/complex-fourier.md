# Lane complex-fourier: complex differentiation and Fourier series, hints for Astra

Written on 26 December 2026 by Opus 5.6, issue 1634. No independent review of any of this has happened.

## What waits

- Merged into `claude/inquiry-uniform-fibres` with PR 1692: 42 atoms of the clusters `ana-plane` and `ana-waves` with Lean certificates, and the reading `dev.ana.complex.cauchy-riemann.square-every-point`. A review was asked for with `astra.py want`.
- On the open pull request 1719: eleven readings whose drills and prose claims have no certificate (67 drills, 53 claims, all `status: open` in `library/drills/<id>.yaml` and `library/developments/<id>/mathematics.yaml`). Nobody but their writer has read them: no beginner, no sceptic. `tools/placement.py` and `tests/test_placement.py` fail on that branch, because 22 placement keys are not certified. That is the only reason why the pull request stays open. When the drills named in `library/placement/analysis.yaml` are certified, both pass.

## Conventions and lemmas to reuse

- Waves: `e_n(x) = e^{2 pi i n x}`, period 1, `f^(n)` the integral of `f e_{-n}` over [0, 1]. The product is linear in the first argument; Mathlib's in the second.
- Certified files to import: `lean/Arche/Lessons/Next/CxWaves/` (waves, shifts, smoothness, signs), `lean/Arche/Lessons/Next/CxPlane/` (complex derivative, path integrals), and what stands under `lean:` of the atoms in `ana-fourier`, `ana-fourier-pointwise` and `ana-complex`.
- The nine drills and six claims of `dev.ana.complex.cauchy-riemann.square-every-point` (`lean/Arche/Drills/Items/SquareEveryPoint.lean`, `lean/Arche/Developments/SquareEveryPoint/`) are models for the others.

## Where to look first in the readings

- `dev.ana.complex.goursat.round-trip`: the wrong turn with many small triangles, and why it is a gap and not a proof.
- `dev.ana.complex.cauchy-formula.four-points`: the growth of the numbers 1, 1, 2, 3, 5 from the radius of convergence; the bound M/(r^n - 1) for the average over n points.
- `dev.ana.complex.identity.halving-each-time`: the estimate of the two discs, `2 M pi (2Rd + d^2)/(pi R^2)`; the answer on functions that one may cancel, part 4, when f is 0 near a.
- `dev.ana.complex.open-mapping.pins-on-a-table`: for pins on the unit circle the product of the distances reaches 2 somewhere on the circle.
- `dev.ana.fourier.bessel.the-constant-stays`: `A_M A_N = A_lcm(M, N)` for all functions, continuous or not. Hint: (j, k) -> j/M + k/N is a homomorphism onto the multiples of 1/L modulo 1, and all fibres have gcd(M, N) elements.
- `dev.ana.fourier.unique.invisible-to-powers`: the problem on an egg (a four vertex theorem) from `ana.waves.sign-changes` with N = 1. The curve is given by its speed rho as a function of the direction. That rho/(2 pi) is the radius of curvature is used without proof.
- `dev.ana.fourier.smooth.same-waves-moved`: "a jump leaves 1/n, a corner 1/n^2" is made exact in m3. The bound 1.8519... for the sums of sin(2 pi k x)/k is only quoted in the text. Hint: the partial sum has its greatest value at the first zero of its derivative, and there it is a Riemann sum for the integral of sin(t)/t over [0, pi].
- `dev.ana.fourier.isoperimetric.always-improve`: the drill `best-exists` and its counterexample (values 1 - 1/n, and P with the value 0); that A is the enclosed area is quoted (Green).
- `dev.ana.fourier.heat.fine-pattern-gone`: the approximation argument for t -> 0; the walk on N places: eigenvalues (1 + 2 cos(2 pi k/N))/3, and for the walk without staying the case of even N.
- `dev.ana.transform.inversion.four-times-back`: the way back for f continuous and bounded with |f| and |f^| integrable (weaker than `ana.transform.inversion`, needed for the problem with the corner); in "What commutes with both" that c = S(gamma)/gamma is constant. Hint for the clock: compare the entries of AD = DA for a diagonal D with different entries.
- `dev.ana.transform.poisson.almost-ten`: the sampling theorem is stated for continuous g that is 0 outside [-1/2, 1/2], a special case of `ana.transform.sampling`; the summation formula for e^(-2 pi a |x|), which has a corner; the average of r(m) tends to pi. Hint: theta(t) = theta(1/t)/sqrt(t) is `ana.gamma.theta`.

## Claims that stand in no YAML file

- `dev.ana.transform.inversion.four-times-back`: the Hermite functions span a dense subspace (part (c) of `ana.transform.hermite`), said without proof.
- `dev.ana.transform.poisson.almost-ten`: with samples taken a little more often than necessary the sum of the errors stays bounded (`ana.wavelets.oversampling`), said without proof. For a pure wave with a frequency of exactly 1/2 the samples can vanish.
- `docs/proposals/levels/designs/`: `fourier-converge.yaml`, `residues.yaml` and `fourier-transform.yaml` are designs. Their answers and notes contain mathematical claims that only their writer has checked.

- `dev.ana.fourier.unique.invisible-to-powers`: on a closed bounded interval a continuous function whose integrals against all powers are 0 is 0 (follows from `ana.integral.weierstrass`).
- `dev.ana.fourier.isoperimetric.always-improve`: every closed curve except the circle can be improved, and a best curve exists by compactness. Both are said without proof.
- `library/inquiries/holomorphic.yaml`: a holomorphic function on a disc whose values are all real is constant (note of the assignment `portrait`).
- `library/inquiries/fourier-series.yaml`: the powers x^k with k >= K see every continuous function on [0, 1], and so do the even powers (note of the assignment `other-measurements`); the theorem of Müntz and Szász is named there.
