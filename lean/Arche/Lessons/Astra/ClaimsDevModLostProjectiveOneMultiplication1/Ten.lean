import Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Idempotent

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Ten
open Idempotent
noncomputable section
abbrev R := ZMod 10
abbrev P := left (5 : R)
abbrev Q := left (1 - (5 : R))

lemma members (x : R) : x ∈ P ↔ x = 0 ∨ x = 5 := by
  rw [P, left, Submodule.mem_span_singleton]
  change (∃ r : ZMod 10, r * 5 = x) ↔ _
  revert x
  decide +kernel

theorem clocks :
    (∀ x : R, x ∈ P ↔ x = 0 ∨ x = 5) ∧
    (∀ x : R, x ∈ Q ↔ x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8) ∧
    IsCompl P Q ∧ (∀ x : ZMod 4, x*x = x ↔ x = 0 ∨ x = 1) := by
  refine ⟨members, ?_, (Idempotent.certificate.{0,0,0} (5:R) (by decide)).1, by decide⟩
  simp only [Q,left,Submodule.mem_span_singleton,smul_eq_mul]
  decide +kernel

theorem certificate :
    (∀ x : R, x ∈ P ↔ x = 0 ∨ x = 5) ∧ Module.Projective R P ∧ ¬ Module.Free R P ∧
    ∀ {M : Type*} [AddCommGroup M] [Module R M] (μ : M →ₗ[R] P) (y : M),
      μ y = gen (5:R) → μ ((5:R) • y) = gen (5:R) ∧ (2:R) • (5:R) • y = 0 := by
  refine ⟨members, (Idempotent.certificate.{0,0,0} (5:R) (by decide)).2.1, ?_, ?_⟩
  · intro hf
    have : Nontrivial P := ⟨gen (5:R), 0, fun he =>
      (by decide : (5:R) ≠ 0) (congrArg Subtype.val he)⟩
    apply (by decide : (2:R) ≠ 0)
    apply eq_of_smul_eq_smul (α := P)
    intro x
    apply Subtype.ext
    change (2:R) * x.val = 0 * x.val
    rcases (members _).mp x.property with h|h <;> rw [h] <;> decide
  · intro M _ _ μ y hy
    rw [map_smul,hy,← mul_smul,show (2:R)*5 = 0 by decide,zero_smul]
    exact ⟨Subtype.ext (by change (5:R)*5 = 5; decide),rfl⟩
end
end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Ten
