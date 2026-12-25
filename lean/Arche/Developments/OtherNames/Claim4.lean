import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OtherNames.Claim4

/-!
Certificate for the claim `m4` of
`dev.grp.permutations.conjugacy-is-cycle-type.other-names`, stated in the problem "A film run
backwards". The group of non-zero real numbers under multiplication is `ℝˣ`.
-/

/-- The number 2 as an element of the group of non-zero real numbers. -/
noncomputable def two : ℝˣ := Units.mk0 2 two_ne_zero

/-- The certificate. For every permutation `t` of a finite set some permutation `s` of the set has
`s t s⁻¹ = t⁻¹`. In the group of non-zero real numbers no `s` has `s 2 s⁻¹ = 2⁻¹`, and `s a s⁻¹ = b`
for some `s` exactly when `b = a`. -/
theorem certificate :
    (∀ (X : Type*) [Finite X] (t : Equiv.Perm X), ∃ s : Equiv.Perm X, s * t * s⁻¹ = t⁻¹) ∧
    ((two : ℝ) = 2 ∧ ¬ ∃ s : ℝˣ, s * two * s⁻¹ = two⁻¹) ∧
    ∀ a b : ℝˣ, (∃ s : ℝˣ, s * a * s⁻¹ = b) ↔ b = a := by
  refine ⟨fun X _ t => ?_, ⟨rfl, ?_⟩, fun a b => ?_⟩
  · classical
    have := Fintype.ofFinite X
    exact isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 (Equiv.Perm.cycleType_inv t).symm)
  · rintro ⟨s, hs⟩
    rw [mul_inv_cancel_comm] at hs
    have h : (2 : ℝ) = 2⁻¹ := congrArg Units.val hs
    norm_num at h
  · constructor
    · rintro ⟨s, hs⟩
      rw [← hs, mul_inv_cancel_comm]
    · rintro rfl
      exact ⟨1, by simp⟩

end Arche.Developments.OtherNames.Claim4
