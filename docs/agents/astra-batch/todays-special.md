# "Right everywhere, wrong as a whole" (issue 1582): what Astra should certify and review

State on 26 December 2026, 00:50 Rome. Base branch: `claude/inquiry-uniform-fibres`. Everything below was written by Opus 5.6.

## To certify in Lean

Nothing for the ten readings below: all their drills and all 68 claims in their `mathematics.yaml` have certificates, and so have all proofs, solutions and witnesses of the clusters `grp-repairs`, `top-choices` and `nt-places`. Certificates for later readings are added here when the readings are written.

One statement is quoted without a certificate, and the page says so:

| Where | Claim | Hint |
|---|---|---|
| `dev.nt.places.approximation.who-pays`, after the box "The p-adic numbers"; atom `nt.padic.numbers` | The classes of Cauchy sequences of fractions for the size at p, modulo sequences with limit 0, form a field; the size extends to it; every Cauchy sequence in it converges. | Mathlib: `Padic`, `padicNormE`, `CompleteSpace ℚ_[p]` (`Mathlib/NumberTheory/Padics/PadicNumbers.lean`) |

## To review independently (nobody but Opus 5.6 has read them)

Readings, `library/developments/<id>.md` with `library/drills/<id>.yaml`:

1. `dev.comb.heights.loops.which-sign-is-wrong` (PR 1588)
2. `dev.grp.sections.cocycle.square-roots` (PR 1599)
3. `dev.top.sheaves.sheaf.near-each-point` (PR 1609)
4. `dev.top.sheaves.exact.around-the-lamp` (PR 1611)
5. `dev.top.choices.classes.paper-rings` (PR 1616)
6. `dev.nt.places.approximation.who-pays`, `dev.nt.padic.hensel.what-will-last`, `dev.nt.quadratic.formulas.every-second-number` (PR 1655)
7. `dev.nt.quadratic.product.never-alone`, `dev.nt.quadratic.ternary.down-and-up` (PR 1703)

1 to 6 are in `main`, 7 only in the base branch.

Where faults are most likely, from the earlier rounds: closing summaries, captions and margin notes. Look for a missing "other than zero", "need not" said as "is not", one direction shown for an equivalence, and the cases a square, a = b, p = 2, infinity.

Sentences to test first:

- `never-alone`: the reduction of the product formula to the pairs −1, −1; −1, 2; −1, p; 2, p; p, q. "Conversely the formula contains all three."
- `down-and-up`: the passage from b to b' at places where a is a square; "The number |a| + |b| becomes smaller in each step, as long as the larger one is at least 2"; the paragraph on groups where a is a square at a place.
- `every-second-number` and `square-roots`: the theorem about the group with two kinds of elements, and the sentence that says which map connects the two pages.
- `around-the-lamp`, `paper-rings`: every sentence of the form "the same idea".

Atoms of these inquiries: clusters `grp-repairs`, `top-choices`, `nt-places`. Designs: `docs/proposals/levels/designs/cocycle.yaml`, `sheaves.yaml`, `hasse.yaml`.
