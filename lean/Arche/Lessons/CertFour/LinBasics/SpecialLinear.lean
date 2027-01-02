import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.SpecialLinear

open Matrix

/-- grp.linear.special-linear-group.proof-subgroup-test.

The matrices of determinant 1 in `GL_n(F)` contain `I` and are closed under products and inverses:
they are the elements of a subgroup. -/
theorem subgroup (F : Type*) [Field F] (n : ℕ) :
    ∃ H : Subgroup (GL (Fin n) F), ∀ A : GL (Fin n) F, A ∈ H ↔ A.val.det = 1 := by
  have one : (1 : GL (Fin n) F).val.det = 1 := by rw [Units.val_one, det_one]
  have mul : ∀ A B : GL (Fin n) F, A.val.det = 1 → B.val.det = 1 → (A * B).val.det = 1 := by
    intro A B hA hB
    rw [Units.val_mul, det_mul, hA, hB, one_mul]
  have inv : ∀ A : GL (Fin n) F, A.val.det = 1 → (A⁻¹).val.det = 1 := by
    intro A hA
    calc (A⁻¹).val.det = A.val.det * (A⁻¹).val.det := by rw [hA, one_mul]
      _ = (A * A⁻¹).val.det := by rw [Units.val_mul, det_mul]
      _ = 1 := by rw [mul_inv_cancel, one]
  exact ⟨⟨⟨⟨{A | A.val.det = 1}, fun {A B} => mul A B⟩, one⟩, fun {A} => inv A⟩, fun A => Iff.rfl⟩

end Arche.Lessons.CertFour.LinBasics.SpecialLinear
