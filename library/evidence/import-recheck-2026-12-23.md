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
