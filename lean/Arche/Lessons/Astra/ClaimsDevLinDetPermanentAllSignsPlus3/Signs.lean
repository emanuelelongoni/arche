import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus3.Signs
open Equiv Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def count (A : Matrix ι ι ℤ) (s : ℤˣ) : ℕ :=
  (univ.filter fun σ : Perm ι => Perm.sign σ = s ∧ (∏ i, A (σ i) i) = 1).card

theorem certificate (A : Matrix ι ι ℤ) (h : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.permanent = (count A 1 : ℤ) + count A (-1) ∧
    A.det = (count A 1 : ℤ) - count A (-1) := by
  have binary (σ : Perm ι) : (∏ i, A (σ i) i) = 0 ∨ (∏ i, A (σ i) i) = 1 := by
    by_cases hz : ∃ i, A (σ i) i = 0
    · obtain ⟨i, hi⟩ := hz
      exact Or.inl (prod_eq_zero (mem_univ i) hi)
    · exact Or.inr (prod_eq_one fun i _ => (h _ _).resolve_left fun e => hz ⟨i,e⟩)
  have expand (s : ℤˣ) : (count A s : ℤ) =
      ∑ σ : Perm ι, if Perm.sign σ = s ∧ (∏ i, A (σ i) i) = 1 then (1 : ℤ) else 0 := by
    rw [sum_boole, count]
  rw [permanent, det_apply', expand, expand, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro σ _ <;>
    rcases binary σ with e | e <;> rcases Int.units_eq_one_or (Perm.sign σ) with t | t <;>
    simp [e, t]

end Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus3.Signs
