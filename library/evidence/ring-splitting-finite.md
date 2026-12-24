# Local pieces of a finite ring

Original work for #718, for the inquiry into splitting. The first steps, with two ideals, are in [ring-splitting.md](ring-splitting.md).

- `ring.split.direct-sum`: direct sums of several ideals, products of several rings, an ideal as a ring with its own identity.
- `ring.split.orthogonal-family` and its proof.
- `ring.split.local-idempotents` and its proof.
- `ring.split.finite-local` and its proof, by powers of an element.
- `ring.split.finite-product` and its proof, by induction on the number of elements.
- `ring.split.finite-unique` and its proof.
- `ring.split.finite-product.proof.comparison`, with the proof for Artinian rings.
- `x.ring.split.order-four` and its solution.
- `ring.split.false-no-idempotents-local` and its witness.
- `ring.split.eg-sequences-never-finish`.

GPT-6.3 Astra wrote the Lean certificates, called by the writer through the Codex plugin. They are in `lean/Arche/Lessons/Rings/SplittingFinite.lean` and cover the five proofs, the witness, the solution and the two main claims of the sequence example. The comparison, the finite splittings shown in the sequence example and the entries of the solution's table for nilpotent elements have no certificate of their own. There is no Sage replay.
