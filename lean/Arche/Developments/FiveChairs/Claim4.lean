import Mathlib.GroupTheory.Perm.List

set_option autoImplicit false

namespace Arche.Developments.FiveChairs.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.permutations.transposition-graph.five-chairs`, stated in
the section "Rounds of three".

In a product the factor on the right acts first. The points are the elements of any set `X`, finite
or not.
-/

open Equiv

/-- The round `(a b c)`, which sends `a` to `b`, `b` to `c` and `c` to `a`. -/
def round {X : Type*} [DecidableEq X] (a b c : X) : Perm X := [a, b, c].formPerm

/-- For three different points the round does what its description says, and fixes all others. -/
theorem round_apply {X : Type*} [DecidableEq X] {a b c : X} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x : X) :
    round a b c x = if x = a then b else if x = b then c else if x = c then a else x := by
  simp only [round, List.formPerm_cons_cons, List.formPerm_singleton, mul_one, Perm.mul_apply,
    swap_apply_def]
  grind

/-- The claim `m4`. -/
theorem certificate (X : Type*) [DecidableEq X] :
    -- the round `(a b c)` sends `a` to `b`, `b` to `c`, `c` to `a` and fixes every other point
    (∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      round a b c a = b ∧ round a b c b = c ∧ round a b c c = a ∧
        ∀ x, x ≠ a → x ≠ b → x ≠ c → round a b c x = x) ∧
    -- `(a b c) = (a c)(a b)` and `(a b)(a c) = (a c b)`
    (∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      round a b c = swap a c * swap a b ∧ swap a b * swap a c = round a c b) ∧
    -- `(a b)(c d) = (a c b)(a c d)`
    (∀ a b c d : X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      swap a b * swap c d = round a c b * round a c d) := by
  refine ⟨fun a b c hab hac hbc => ?_, fun a b c hab hac hbc => ⟨?_, ?_⟩,
    fun a b c d hab hac had hbc hbd hcd => ?_⟩
  · simp only [round_apply hab hac hbc]
    grind
  · ext x
    rw [round_apply hab hac hbc, Perm.mul_apply, swap_apply_def, swap_apply_def]
    grind
  · ext x
    rw [round_apply hac hab hbc.symm, Perm.mul_apply, swap_apply_def, swap_apply_def]
    grind
  · ext x
    rw [Perm.mul_apply, Perm.mul_apply, round_apply hac had hcd,
      round_apply hac hab hbc.symm, swap_apply_def, swap_apply_def]
    grind

end Arche.Developments.FiveChairs.Claim4
