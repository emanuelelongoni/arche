# Linear algebra: hints for the reviewer

Pull request 1709, open until certified: ten readings, two assignments files, one design. Written by Claude Opus 5.6. No beginner and no sceptic has read the texts.

## Where to look first

- Closing sentences in italics, captions, answers in the folds and notes of the exercises. In earlier readings nearly all errors were there, and not in theorems or keys.
- `dev.lin.canonical.chains.impossible-ranks`: the second proof (a longest chain has a complement), and problem "Doubling instead of pushing".
- `dev.lin.canonical.cyclic.six-of-168`: the section "A name for every operator" gives only the idea of why the list is unique. The full proof stands in `dev.lin.canonical.fields.a-real-one`.
- `dev.lin.canonical.fields.a-real-one`: problem "Only one quarter turn", part (b), the step with the nearest corner of a square.
- `dev.lin.canonical.squares.a-few-zeros`: G. W. Cross and P. Lancaster, Square roots of complex matrices, Linear and Multilinear Algebra 1 (1974), 289 to 293, was seen only through its abstract. Is their condition the one of `lin.canonical.square-root`?
- `dev.lin.svd.polar.hidden-turn`: "The nearest map without stretching", when equality holds.
- `dev.lin.svd.compress.fifty-terms`: problem "All points of the photograph", part (b); problem "Smooth tables", the numbers in part (c). The date of Eckart and Young (1936) is from memory with the DOI.
- `dev.lin.svd.random.black-box`: `ana.sparse.matrix-mean` is quoted and not proved on the page. Problem "One question", part (c).
- `docs/proposals/levels/designs/canonical.yaml` and `docs/proposals/levels/designs/svd.yaml`: the sentences under `leads`, which join subjects.

## Hints for proofs

- Claims and exercises on chains (`ImpossibleRanks`, `AFewZeros`): `lean/Arche/Lessons/Next/LinCanonical/` has the counts of ranks and the theorem on squares. For exercises with given ranks, use `lin.operator.chain-lengths`, not a matrix.
- `OneTinyEntry`, claim on permutation matrices: the multiplicity of a primitive d-th root of unity in the product of the polynomials t^m - 1 is the number of m divisible by d. Then go down from the largest d.
- `ARealOne`, claim on integer matrices with square -1: choose an integer vector with the smallest nonzero value of the form det(v, Av), and take nearest integers away.
- `SixOf168`: finite, but `decide` on 512 matrices is slow. Use the lists of polynomials, or count centralisers.
- `FiftyTerms`, claim on squares: use `lin.svd.low-rank` for B plus the first i - 1 terms of A - B.
- `CrossOnRubber`, opening: intermediate value theorem for f with f(t + pi/2) = -f(t).

## Claims in no program's reach

- The notes of the assignments in `library/inquiries/canonical.yaml` and `library/inquiries/svd.yaml` contain two checks each.

## After the certificates

1. Apply `linear-placement.patch`, which lies in the project files beside this file (placement questions; `tools/placement.py` accepts only certified keys).
2. Merge pull request 1709 into `claude/inquiry-uniform-fibres`.
