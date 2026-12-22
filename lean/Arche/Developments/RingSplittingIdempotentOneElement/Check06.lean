import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check06

universe u

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- `r ∈ R e`. -/
def InLeft {R : Type*} [Ring R] (e r : R) : Prop := ∃ a : R, r = a * e

/-- The first, second, third and sixth statements hold for every idempotent of every ring,
with `f = 1 - e`; the fourth and the fifth fail for `e = E₁₁` in the `2 × 2` integer
matrices. -/
theorem certificate :
    (∀ (R : Type u) [Ring R] (e : R), e * e = e → ∀ r s : R,
      r = r * e + r * (1 - e) ∧
      (InLeft e r → InLeft (1 - e) r → r = 0) ∧
      (InLeft e r → InLeft e (s * r)) ∧
      (s * e = 0 → (r * s) * e = 0)) ∧
    ((!![1, 0; 0, 0] : M) * !![1, 0; 0, 0] = !![1, 0; 0, 0] ∧
      (∃ r s : M, InLeft !![1, 0; 0, 0] r ∧ ¬ InLeft !![1, 0; 0, 0] (r * s)) ∧
      (∃ r s : M, (r * !![1, 0; 0, 0]) * (s * !![1, 0; 0, 0]) ≠ (r * s) * !![1, 0; 0, 0])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ e he r s
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← mul_add, add_sub_cancel, mul_one]
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h1 : r * e = r := by rw [ha, mul_assoc, he]
      have h2 : r * e = 0 := by
        rw [hb, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
      rw [← h1, h2]
    · rintro ⟨a, ha⟩
      exact ⟨s * a, by rw [ha, mul_assoc]⟩
    · intro h
      rw [mul_assoc, h, mul_zero]
  · decide
  · refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ⟨1, (one_mul _).symm⟩, ?_⟩
    rintro ⟨b, hb⟩
    have := congrFun (congrFun hb 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  · exact ⟨!![0, 0; 0, 1], !![0, 0; 1, 0], by decide⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Check06
