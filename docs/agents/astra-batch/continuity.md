# Lane c1, continuity: what waits for Astra

Written by Opus 5.6, 26 December 2026. Issue 1645. Design file: `docs/proposals/levels/designs/continuity.yaml`.

## 1. Certificates needed: PR 1701, branch `claude/project-thread-fkr5mr`, not merged

The claims stand in full in `mathematics.yaml` beside each reading and in the drills (`status: open`). The Lean path and the name of each declaration stand there too.

### `dev.ana.cont.injective-monotone.first-arrivals` (folder `FirstArrivals`)

| Claim | Hint |
|---|---|
| m1, the run with a rest | Piecewise linear; T by cases at 1 |
| m2, the inverse of a strictly increasing function on an interval is continuous, f need not be | Two barriers f(x0 - e), f(x0 + e); or `StrictMonoOn.orderIso` and the order topology on an order-connected set |
| m3, on [0,1) u [2,3] the inverse jumps at 1 | Values just below 1 come from points just below 1 |
| m4, roots | Intermediate value theorem on [0, 1+a], then m2; Mathlib has `Real.rpow` and `NNReal.nthRoot` |
| m5, a rest at every fraction | T = x + tsum of indicators; tail 2^(-N); T(y) - T(x) >= y - x gives s Lipschitz. No interval of times without a level piece: each interval of places contains a fraction |
| m6, one-sided bounds of an increasing function | `Monotone.continuousAt_iff_leftLim_eq_rightLim` |
| m7, strictly increasing and no value skipped: continuous | Choose c = f(z) between f(x0) and f(x0) + e |
| m8, no value skipped, none repeated: strictly monotone and continuous | Three points, the middle value cannot be largest; then m7. No continuity may be assumed |

### `dev.ana.cont.continuous-at-irrationals.marks-everywhere` (folder `MarksEverywhere`)

| Claim | Hint |
|---|---|
| m1, continuous at x iff the oscillation is 0, f not bounded | Mathlib has `oscillation` with `OscillationWithin.eq_zero_iff_continuousWithinAt` and `Oscillation.eq_zero_iff_continuousAt`; compare the definitions |
| m2, for the ruler the oscillation is the height | Finitely many fractions with denominator at most q in a bounded stretch |
| m3, continuous on a countable dense set S: continuous outside of S somewhere | Nest, or the set of points of continuity is a G-delta and Baire |
| m4, additive: oscillation 0 or infinite, the same everywhere | Translation; f(nh) = n f(h) |
| m5, wild: graph dense; one exists | Two independent vectors over the fractions; a basis of R over Q that contains 1 and sqrt 2 |
| m6, limits of points with oscillation at least e | A window around x_n fits into the window around x |
| m7, g(x+y) = g(x)g(y) | Logarithm, then the additive case |

The atoms on these two pages (`ana.cont.injective-monotone`, `monotone-jumps`, `changing-places`, `continuous-at-irrationals`, `additive`, `false-additive`, `ana.second-proofs.oscillation`) are older. Those that have no certificate are in the general list of atoms.

## 2. Review wanted

- PR 1679, merged into the base branch and certified, without an independent review: the design, `dev.ana.cont.universal-chord.kilometre-nobody-ran`, and `dev.ana.cont.extreme.fastest-kilometre`. The first was doubted by a fresh reader. The second was read only by its writer and by the writer of its certificates, so look at its prose first.
- The two readings of section 1: read only by their writer. Look most carefully at "How many rests?" (the runner who rests at every fraction), at the pause on exchanging the roles, and at the footnote on Baire's theorem.
- PR 1701, designs `implicit.yaml` and `second-order.yaml`: examples and counterexamples in the notes were worked out by the writer only.

## 3. After that

Certify, correct, then merge the pull request into `claude/inquiry-uniform-fibres`. The arrangement of the whole inquiry (`library/inquiries/continuity.yaml`) can be written then.
