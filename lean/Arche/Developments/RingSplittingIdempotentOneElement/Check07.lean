import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Prod

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check07

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- The map `r ↦ (re, r(1 - e))` preserves products, pairs being multiplied coordinate by
coordinate. -/
def PreservesProducts {R : Type*} [Ring R] (e : R) : Prop :=
  ∀ r s : R,
    ((r * s) * e, (r * s) * (1 - e)) = (r * e, r * (1 - e)) * (s * e, s * (1 - e))

theorem of_central {R : Type*} [Ring R] (e : R) (he : e * e = e)
    (hc : ∀ r : R, r * e = e * r) : PreservesProducts e := by
  intro r s
  have key : ∀ f : R, f * f = f → (∀ r : R, r * f = f * r) →
      (r * s) * f = (r * f) * (s * f) := by
    intro f hf hfc
    rw [mul_assoc r f, ← mul_assoc f, ← hfc s, mul_assoc s, hf, ← mul_assoc]
  have he' : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  have hc' : ∀ r : R, r * (1 - e) = (1 - e) * r := by
    intro r
    rw [mul_sub, mul_one, sub_mul, one_mul, hc]
  rw [Prod.mk_mul_mk, key e he hc, key _ he' hc']

/-- The upper triangular `2 × 2` integer matrices, as a ring of their own. -/
def U : Subring M where
  carrier := {A | A 1 0 = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at *
    rw [hA, hB, add_zero]
  neg_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply] at *
    rw [hA, neg_zero]
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]

/-- The matrix `P` with entries `1, 0` on the diagonal, as an element of `U`. -/
def P : U := ⟨!![1, 0; 0, 0], show (!![1, 0; 0, 0] : M) 1 0 = 0 by simp⟩

/-- The matrix with a single `1` in the upper right corner, as an element of `U`. -/
def V : U := ⟨!![0, 1; 0, 0], show (!![0, 1; 0, 0] : M) 1 0 = 0 by simp⟩

/-- Each `e` is idempotent; the map preserves products in the first, third and fifth cases
and does not in the second and fourth. The cases are listed in the order of the check. -/
theorem certificate :
    ((5 : ZMod 10) * 5 = 5 ∧ PreservesProducts (5 : ZMod 10)) ∧
    ((1 - !![1, 0; 0, 0] : M) * (1 - !![1, 0; 0, 0]) = 1 - !![1, 0; 0, 0] ∧
      ¬ PreservesProducts (1 - !![1, 0; 0, 0] : M)) ∧
    ((1 : M) * 1 = 1 ∧ PreservesProducts (1 : M)) ∧
    (P * P = P ∧ ¬ PreservesProducts P) ∧
    (((1, 0) : ℤ × M) * (1, 0) = (1, 0) ∧ PreservesProducts ((1, 0) : ℤ × M)) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨one_mul 1, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact of_central _ (by decide) fun r => mul_comm _ _
  · intro h
    have := congrArg Prod.fst (h !![1, 0; 0, 0] !![0, 1; 0, 0])
    revert this
    rw [Prod.mk_mul_mk]
    change ¬ _ = _
    decide
  · exact of_central _ (one_mul 1) fun r => by rw [mul_one, one_mul]
  · apply Subtype.ext
    change (!![1, 0; 0, 0] : M) * !![1, 0; 0, 0] = !![1, 0; 0, 0]
    decide
  · intro h
    have := congrArg (fun p : U × U => (p.2 : M)) (h P V)
    revert this
    change ¬ ((!![1, 0; 0, 0] * !![0, 1; 0, 0] : M) * (1 - !![1, 0; 0, 0]) =
      (!![1, 0; 0, 0] * (1 - !![1, 0; 0, 0])) * (!![0, 1; 0, 0] * (1 - !![1, 0; 0, 0])))
    decide
  · exact Prod.ext (one_mul 1) (zero_mul 0)
  · refine of_central _ (Prod.ext (one_mul 1) (zero_mul 0)) fun r => ?_
    refine Prod.ext ?_ ?_
    · simp
    · simp

end Arche.Developments.RingSplittingIdempotentOneElement.Check07
