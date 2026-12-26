import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Arche.Developments.AroundTheLamp.Claim3

/-!
Certificate for the claim `m3` of `dev.top.sheaves.exact.around-the-lamp`, stated in the section
"The rule for the differences" and in the note "Two equal indices".
-/

/-- The rule for three indices: `f_ij + f_jk = f_ik`. -/
def Rule {ι A : Type*} [AddCommGroup A] (f : ι → ι → A) : Prop :=
  ∀ i j k, f i j + f j k = f i k

/-- The claim `m3`, for every abelian group `A` and every set `ι` of indices. -/
theorem certificate {ι A : Type*} [AddCommGroup A] :
    -- the rule gives `f_ii = 0` and `f_ji = -f_ij`
    (∀ f : ι → ι → A, Rule f → (∀ i, f i i = 0) ∧ ∀ i j, f j i = -f i j) ∧
    -- the differences `s_j - s_i` satisfy the rule
    ∀ s : ι → A, Rule fun i j => s j - s i := by
  refine ⟨fun f h => ?_, fun s i j k => ?_⟩
  · have h0 (i) : f i i = 0 := by simpa using h i i i
    exact ⟨h0, fun i j => eq_neg_of_add_eq_zero_right ((h i j i).trans (h0 i))⟩
  · change s j - s i + (s k - s j) = s k - s i
    abel

end Arche.Developments.AroundTheLamp.Claim3
