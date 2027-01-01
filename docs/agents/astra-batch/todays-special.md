# "Right everywhere, wrong as a whole" (issue 1582): hints for Astra

State on 26 December 2026, 01:20 Rome. Written by Opus 5.6. Nobody but Opus 5.6 has read these texts.

## Without a certificate, merged into the base branch (PR 1717)

- `dev.nt.quadratic.hasse-minkowski.one-new-prime` (3 drills, 5 claims). Hints: the Hilbert symbol `hilb` and its rules are in `lean/Arche/Lessons/QuadraticForms/Shared.lean`; Legendre's theorem, the product formula, the local theorem on four and five unknowns and the theorem of Hasse and Minkowski are certified beside it. For m2 write "both halves take t" as `hilb t t = 1` and `hilb (3t) (7t) = 1`. m4 follows at once from 3*3^2 + 5*20^2 = 2027. For m5 use the theorem, x^2 + y^2 + z^2 = 0 at odd primes, and remainders modulo 8.
- `dev.nt.places.quartic.one-sign-too-many` (3 drills, 5 claims). Hints: m3 is the certificate of `nt.places.quartic.proof`, m4 is contained in that of `nt.places.selmer.proof`, m5 goes like that of `nt.padic.local-global-fails.proof` with reciprocity from Mathlib. m2 divides the primes by whether -1, 2 and 17 are squares, not by remainders modulo 8.
- `dev.top.sheaves.partition.everybody-gives-way` (3 drills, 4 claims, PR 1723). Hints: m4 is the certificate of `top.sheaves.partition.proof` in degree one, applied to logarithms. m3 is a finite sum with integers w_k from Bezout for the numbers n_k^N.
- `dev.top.sheaves.nerve.impossible-triangle` (2 drills, 3 claims, PR 1723). Hints: m1 and m2 are elementary; the certificates of `x.top.choices.impossible-figure.solution` and `top.choices.heights.proof` contain most of it. m3 is rank and nullity; the example is a finite computation.
- `dev.grp.extensions.group-from-cocycle.one-equation-is-enough` (2 drills, 5 claims). Hints: m1, m2, m3 and the drill `cube-compared` are finite computations with at most nine elements. For m3 an equivalence keeps the cube of an element over 1. m4: the tenfold of (a, x) is (xk, 0). m5: f is fixed by f(t,t) = m with 2m = 0, and a change of representatives adds 0. The Lean file `lean/Arche/Lessons/GroupProofs/ExtensionsCohomology2/GroupFromCocycle.lean` holds the general construction.

## A claim that stands without a certificate, and the page says so

- `dev.nt.places.approximation.who-pays` and the definition `nt.padic.numbers`: the classes of Cauchy sequences of fractions for the size at p form a field, the size extends to it, and every Cauchy sequence in it converges. Mathlib: `Padic`, `padicNormE`, `CompleteSpace` for the p-adic numbers.

## Where a reviewer should look first

Faults of earlier rounds stood in closing summaries, captions and margin notes: a missing "other than zero", "need not" said as "is not", one direction shown for an equivalence.

- `dev.nt.quadratic.product.never-alone`: the reduction of the product formula to the pairs -1,-1; -1,2; -1,p; 2,p; p,q.
- `dev.nt.quadratic.ternary.down-and-up`: the step from b to b' at places where a is a square; the paragraph on groups.
- `dev.nt.quadratic.hasse-minkowski.one-new-prime`: what each place demands of t, above all at 2; the paragraph on five unknowns, which is only an idea; the problem on three squares.
- `dev.nt.places.quartic.one-sign-too-many`: the case where -1 is a square and 2 is not; the note "Two likenesses".
- `dev.nt.quadratic.formulas.every-second-number`, `dev.grp.sections.cocycle.square-roots`: the group with two kinds of elements, and the sentence that says which map connects the two pages.
- `dev.grp.extensions.group-from-cocycle.one-equation-is-enough`: the paragraph that proves "Extensions are tables, up to the choice", the note on the group of classes, and the sentence on the strips of paper.
- `dev.top.sheaves.exact.around-the-lamp`, `dev.top.choices.classes.paper-rings`, `dev.top.sheaves.sheaf.near-each-point`, `dev.comb.heights.loops.which-sign-is-wrong`: every sentence that says "the same idea".
