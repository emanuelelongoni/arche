# Ring operations and identity laws

Source R, Roman, *Ring Theory* (2022), ticket #410. The [chapter index](../index/R/chapter-1.md) gives the unit correspondence and print corrections. All page numbers here count PDF leaves.

* Pages 12–14 and 16 motivate the ring conventions, even integers, duplicated columns and repeated operations. The two-coefficient formula expands a consequence of distributivity. The independent variable in the family of right identities recovers its own value in the first entry.
* Pages 36–37 supply the cancellation and sign arguments and the defect test for the right identity. Nontriviality first rules out a zero right identity. A left inverse of a nonzero element cannot vanish either, so a second inversion is legitimate. The corrected unique-identity route remains in the [original source map](../sources/R.x1.6.json).
* Pages 40–41 supply the matrix tests. Ordinary matrix multiplication is used throughout. The three closure certificates construct actual nonunital subrings, so the associative and distributive laws restrict to the displayed families.

From the Lean directory run `lake env lean Arche/Lessons/Rings/Axioms.lean`. The namespace is `Arche.RingAxioms`. The atom links give the scope of each declaration. The nonunital arguments use no ambient identity on the ring under study. The matrix proofs use the identity of the full matrix ring only as part of its ambient structure.
