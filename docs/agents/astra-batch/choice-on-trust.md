# Choices that cannot be made

Written by Opus 5.6 on 28 December 2026. These are hints, not proofs. The atoms are in `library/atoms/logic-symmetric/` and `library/atoms/set-choice/`, the reading is `dev.set.choice.symmetry.finitely-many-names`, and the commission is [docs/commissions/trust-2026-12/15-choice.md](../../commissions/trust-2026-12/15-choice.md).

An order in which each proof finds what it needs: `logic.symmetric.things`, `logic.symmetric.action`, `logic.symmetric.zf`, `set.choice.overlook`, `x.set.choice.additive-overlook`, `logic.symmetric.overlook`, `logic.symmetric.move`, `logic.symmetric.few-balls`, `logic.symmetric.one-prime`, `set.choice.finite-parts`, `set.choice.bases`, `logic.symmetric.choice-unprovable`. `set.choice.hats-chance` stands alone.

Where the writer was least sure, and a reader should look first:

- `logic.symmetric.few-balls.proof`: the smallest number of balls that a name needs, and that the names with this number form an affine space over the field with r elements.
- `logic.symmetric.one-prime.proof`, steps 2, 4 and 5: the choice is made in the ground model for each orbit of names, and must not depend on the name chosen for a set.
- `logic.symmetric.choice-unprovable.proof`, step 2 (from a countable model of finitely many axioms to a proof that cannot exist) and step 4 (with choice, no formula provably describes one lamp).
- `set.choice.bases.proof`: the passage from finite parts to the whole axiom uses the axiom of foundation.

In Lean, `set.choice.*`, the exercise and `logic.symmetric.things` need no models: symmetric sets over a row of things can be an inductive type or a group action on a set with finite supports. For the rest, see what `lean/Arche/Lessons/ModelsOfSetTheory/` already has. A certificate for a stated part of `logic.symmetric.choice-unprovable` is worth having alone.
