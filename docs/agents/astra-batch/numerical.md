# Numerical mathematics (issue 1645, lane c4)

Writer: Opus 5.6. Merged and certified: 58 atoms `lin.numeric.*` and `x.lin.numeric.*` with the design of the inquiry `numerics` (PR 1699). They are asked for with `tools/astra.py want`. Everything else of this lane waits on open pull requests.

## Merged atoms: where to look first

- `lin.numeric.qr-solve`: is the constant right for the whole procedure, including the step in which an entry is set to 0 and the columns that are already 0?
- `lin.numeric.rotation`: the exact rotation belongs to the exact entries (a, b), the calculated one to rounded c and s. The proof must not mix them.
- `lin.numeric.residual`: the case y = 0, and A = 0.
- `lin.numeric.elimination`: the condition is only that no u_jj with j < n is 0.
- `lin.numeric.iteration`: "one and the same limit" is essential. For G = I each start converges.

## Six readings on an open pull request: hints for the certificates

- `dev.lin.numeric.condition.whose-fault`: all claims about the matrix with the rows (1, 0.99), (0.99, 1) follow from |Av|^2 = 1.99^2 s^2 + 0.01^2 d^2, where s and d are the coordinates along (1,1) and (1,-1). `lean/Arche/Lessons/Next/C4Numeric/Shared.lean` has lemmas that can be used again.
- `dev.lin.numeric.elimination.small-pivot`: rounding to a nearest number of three digits is defined in `lean/Arche/Lessons/Next/C4Numeric/` (files Rounding, Digits, SmallPivot). The numbers of the experiment (relative error 0.55, 0.001, 10^-7) come from `library/evidence/replays/lin.numeric.calculated-answers.py` and not from a proof.
- `dev.lin.numeric.orthogonal.error-carried-back`: for "The error goes home" sum the errors after carrying them back, as in the certificate of `lin.numeric.qr-solve`. The numbers with three digits can be decided by `norm_num` once each rounded value is named.
- `dev.lin.numeric.repetition.two-people`: 757 and 379 rounds follow from the closed form of the error, not from running the rounds. The claim on chances needs a finite Markov chain with an absorbing state, or a sum over paths.
- `dev.lin.numeric.descent.narrow-valley`: 688 follows from the closed form in `x.ana.optimisation.zigzag`: the error is multiplied by 198/200 in each step. The bound (kappa-1)/(kappa+1) is Kantorovich's inequality.
- `dev.lin.numeric.eigenvalues.where-the-error-points`: the derivative 16^19/(15! 4!) is the implicit function theorem at a simple zero. The list of computed zeros (13.07, 13.91, 15.08) is an experiment, in the same replay.

Where a reviewer should look first in the readings: captions, the takeaways, and sentences with "exactly", "only" or "never". No second reader has seen these texts.

## Placement

The readings have no placement questions yet, because these need certified keys. Planned pairs, for a new file `library/placement/computation.yaml`, once the drills are certified:

- numerics/how-errors-enlarged: three-matrices, smallest-change
- numerics/spoiled-by-the-method: which-operations, large-multipliers
- numerics/where-digits-go: turn-a-vector, who-does-not-enlarge
- numerics/without-touching-matrix: which-die-out, one-mistake
- numerics/how-large-system-solved-by: find-conjugate, steps-needed
- numerics/how-can-eigenvalues-found-at: fastest-choice, small-residual

## Atoms on motions in small steps (`ana.steps.*`), on the same open pull request: hints for the certificates

None of the 17 proofs, witnesses and solutions of these 37 atoms has a certificate. Proof by proof:

- `ana.steps.one-step`: a discrete Gronwall inequality, E(k+1) <= (1 + h L) E(k) + C h^(p+1) + rho, by induction. No calculus is needed for the inequality itself.
- `ana.steps.midpoint`: Taylor to third order along the solution. Constants: 1/6 + 1/8 = 7/24. The hardest part in Lean is the second derivative of f in several variables. If necessary, state the scalar case in `scope`.
- `ana.steps.stages`: the polynomial R is built by induction over the stages, its degree is at most s, and 1/(s+1)! is not 0.
- `ana.steps.recursion-bounded`: bounded if and only if all zeros lie in the closed unit disc and those on the circle are simple. A proof by generating functions or by the companion matrix is equally welcome.
- `ana.steps.dahlquist`: the longest one. Necessity uses f = 0. Look first at the step in which E and the sum of the E(i) are estimated together, for small h.
- `ana.steps.false-more-exact`: the closed form z(k) = h/6 (1 - (-5)^k), by induction. Then N = 1/h.
- `ana.steps.implicit`: inner product with the difference and Cauchy-Schwarz. Check that nothing assumes f to be Lipschitz.
- `ana.steps.oscillator`, `ana.steps.shears`, `ana.steps.rounded`: `ring`, `Matrix.det_fin_two` and an explicit inverse. In `rounded`, no property of the rounding function is used at all.
- `ana.steps.symmetric`: compare the leading term of the error for h and for -h.
- `ana.steps.two-motions`: the bound by the commutator in any submultiplicative norm. The derivative of the product of exponentials is the only analysis.
- `x.ana.steps.areas`: the cross product is unchanged by a push towards the centre and by free motion, both by `ring`.

Where a reviewer should look first: the case h = 0 or an empty interval, whether the direction field is bounded only on the region that the calculated values stay in, and the word "only" in the answers of the design `small-steps`.

## Five readings on motions in small steps, on the same open pull request

30 drills and 37 claims in `mathematics.yaml`, none certified. Hints:

- `dev.ana.steps.order.two-and-a-half`: the claim on rounding (z after 50,000 steps is 1.5, after 100,000 steps 2.5) needs no computation of 100,000 steps: below 1.5 each step adds exactly one unit of the fifth place, from there on two. "More than half a million steps" follows from a lower bound e/(2n) (1 - c/n) for e - (1+1/n)^n.
- `dev.ana.steps.memory.minus-five`: everything about the sharp rule follows from the closed form (1 - (-5)^k)/6. Its error constant comes from Taylor's formula at the old time.
- `dev.ana.steps.stiff.hasty-thermometer`: 2.78 < r < 2.79 is a sign change of R(z) - 1 together with R > 0 and the monotony of R(z) - 1 divided by z.
- `dev.ana.steps.kept.two-planets`: the return after 1068 steps is a computation on whole numbers (`decide` with a compiled step is not allowed, so use `norm_num` or a kernel reduction over `Int` in blocks). The energies of the planets are an experiment and need no certificate.
- `dev.ana.steps.turns.into-the-gap`: the closed group containing e^{t(A+B)} and e^{t[A,B]} follows from the two limits. [D,T] is a computation with 3 by 3 matrices.

Where a reviewer should look first: the pause on symmetric steps in `two-planets` (signs), the sentence "This is still only of order 1", the note on the unbounded law of growth in `two-and-a-half`, and the assignments in `library/inquiries/small-steps.yaml`.

Planned placement pairs, once certified:

- small-steps/do-small-errors-stay-small: add-them-up, read-off-order
- small-steps/why-more-memory-can-hurt: which-stay-bounded, which-converge
- small-steps/when-steps-must-be-tiny: longest-step, which-pull-together
- small-steps/what-must-step-keep: which-keep-area, which-permute
- small-steps/when-motions-take-turns: nothing-lost, which-palindromes
