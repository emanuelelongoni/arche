# Import records renewed by lane w3 of "First words"

The first two are in `import-recheck-2026-12-23.md`.

## Six records renewed after a change of wording, second inquiry of lane w3, 24 December 2026

The records of `cat.forget.laws.proof`, `cat.forget.faithful.proof`, `cat.forget.conservative.proof`,
`cat.forget.post.proof`, `cat.bidual.variance.proof` and `cat.bidual.square.proof` went stale because their
statements, and three of the proofs, were written as full sentences. The claims are the same.

- Commit: `f52924023c3dae3f9a1d1d5e0c2a27be90c5b167`.
- Comparison: the new wording was read against the declarations that the records name.
- Test: `tests/forget.lean` and `tests/bidual.lean` were compiled with the line `import Arche` replaced by the module
  they test. Exit code 0, and the axioms are among the three standard ones.

Run by Opus 5.6.

## One record renewed after a change of wording, third inquiry of lane w3, 24 December 2026

The record of `cat.yoneda.hom.proof` went stale because its statement was written as full sentences. The claim is the same.

- Commit: `7b15329d31684168489ac2a3a834c794df50fe89`.
- Comparison: the new wording was read against the declaration that the record names.
- Test: `tests/yoneda.lean` was compiled with its line `import Arche` replaced by the module it tests. Exit code 0, and the
  axioms are among the three standard ones.

Run by Opus 5.6.

## One record renewed again after merging the linear lane, 25 December 2026

The record of `cat.bidual.variance.proof` was renewed for the second inquiry of lane w3. The merge took the coverage file of the
linear lane, so it is renewed here once more. The claim is the same.

- Commit: `61059eda2e8be7ec3e35d27c97b610683ccd65b4`.
- Comparison: the wording was read against the declaration that the record names.
- Test: `tests/bidual.lean` was compiled again. Exit code 0, and the axioms are among the three standard ones.

Run by Opus 5.6.
