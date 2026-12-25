# Import checks repeated on the versions of 23 December 2026

The records under `commission/coverage/` hash the Lean toolchain, `lean/lakefile.toml` and
`lean/lake-manifest.json`. The move to Lean 4.37.0 with the matching Mathlib, TauCeti and Hex,
and the added package Foundation, made all of them stale.

- Commit: `bd4fb7c8f3b817e8dd03b8c032f6c429392948fc`.
- Build: `lake build Arche`, exit code 0, 23,403 jobs.
- Test: each of the 69 files under `tests/` that a record names was compiled with that build
  (`cd lean && lake env lean ../tests/<name>.lean`). All 69 ended with exit code 0, without `sorry`.
  The printed axioms are among `propext`, `Classical.choice` and `Quot.sound`.
- Result: 496 records in 127 files renewed. For 495 of them no atom, certificate or test had changed
  since the last valid check, only the versions. The remaining one, `ring.divisors.left.proof`, was
  stale before: its statement now says that the ring has an identity, as the Lean theorem assumes.

This repeats Lean checks. It is not a review of the mathematics. Run by Opus 5.6.

## Four records renewed after the port for ticket 168

The four records of `tests/swap_classes.lean` went stale because private lemmas in
`Cosets/NormalSubgroups.lean` and `Cosets/SubgroupProducts.lean` became public. No statement
or proof there changed.

- Commit: `37bed3548c8dce22e9b31241a5737bed679c44f1`.
- Build: every module that imports a changed file, directly or not, exit code 0.
- Test: the file was compiled without its line `import Arche`, so against the modules it names and
  not against the whole library. Exit code 0, and the axioms are among the three standard ones.

Run by Opus 5.6.

## Two records renewed after a change of wording, 24 December 2026

The records of `cat.cancel.injective.proof` and `cat.cancel.surjective.proof` went stale because lane w3 of
the first words gave the two statements a title and a gist and wrote them as full sentences. The claims
are the same: monic means injective, and epic means surjective, among sets. No proof changed.

- Commit: `c1e88d54c1e443bdf7432326868e33b4d07c0dae`.
- Comparison: the new wording was read against `monoSet` and `epiSet`, which say the same.
- Test: `tests/cancellation.lean` was compiled with its line `import Arche` replaced by the module it tests, so
  not against the whole library. Exit code 0, and the axioms are among the three standard ones.

Run by Opus 5.6.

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

## Records renewed for lane l2 of "First words", 24 December 2026

Old definitions and statements on operators were put into full sentences with titles. This made the
records of their proofs stale. No Lean source changed. Each new text was compared with its declaration.

- `tests/quarter_turn.lean`: compiled at `c91eb9982` with the modules that its records name in place of
  `import Arche` and without the imports from TauCeti, which it does not use. Exit code 0. Four records renewed.
- `tests/rail.lean`: compiled in the same way when the definitions of an inner product, of length and of orthogonal
  vectors were written out. Exit code 0. One record renewed.

Run by Opus 5.6.

## Records renewed for lane l1 of "First words", 24 December 2026

Old definitions, statements and proofs on bases, linear maps and dual spaces were put into full sentences
with titles. This made the records of their proofs stale. No Lean source changed. Each new text was compared
with its declaration.

- `tests/coordinates.lean`, `tests/basis_extension.lean`, `tests/bidual.lean`: compiled at `682867e2a` with
  the modules that hold their certificates in place of `import Arche`, and the last one without the imports from
  TauCeti. Exit code 0 for each, and the axioms are among the three standard ones. Fourteen records renewed.

Run by Opus 5.6.

## One record renewed again after merging the linear lane, 25 December 2026

The record of `cat.bidual.variance.proof` was renewed for the second inquiry of lane w3. The merge took the coverage file of the
linear lane, so it is renewed here once more. The claim is the same.

- Commit: `61059eda2e8be7ec3e35d27c97b610683ccd65b4`.
- Comparison: the wording was read against the declaration that the record names.
- Test: `tests/bidual.lean` was compiled again. Exit code 0, and the axioms are among the three standard ones.

Run by Opus 5.6.
