import Mathlib
import Arche.Lessons.CharPoly.Companion

open Matrix Finset Polynomial
namespace Arche.Lessons.Positive.Discs
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- lin.positive.dominant.proof -/
theorem dominant (A : Matrix ι ι ℂ)
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  obtain ⟨x,hx,he⟩ := (A.exists_mulVec_eq_zero_iff).mpr hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => ‖x k‖) ⟨j,mem_univ _⟩
  have hp : 0 < ‖x i‖ := (norm_pos_iff.mpr hj).trans_le (hi j (mem_univ _))
  have row : A i i * x i + ∑ k ∈ univ.erase i, A i k * x k = 0 := by
    rw [add_sum_erase _ (fun k => A i k * x k) (mem_univ i)]
    exact congrFun he i
  apply lt_irrefl (‖A i i‖ * ‖x i‖)
  calc
    _ = ‖∑ k ∈ univ.erase i, A i k * x k‖ := by
      rw [← norm_mul, eq_neg_of_add_eq_zero_left row, norm_neg]
    _ ≤ ∑ k ∈ univ.erase i, ‖A i k * x k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ univ.erase i, ‖A i k‖ * ‖x i‖ := by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi k (mem_univ _)) (norm_nonneg _)
    _ < _ := by rw [← sum_mul]; exact mul_lt_mul_of_pos_right (h i) hp

private theorem rows (A : Matrix ι ι ℂ) (z : ℂ) (hz : z ∈ spectrum ℂ A) :
    ∃ i, ‖z - A i i‖ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ := by
  by_contra! h
  apply hz
  apply dominant
  intro i
  rw [show (algebraMap ℂ (Matrix ι ι ℂ) z - A) i i = z - A i i by
    simp [algebraMap_eq_diagonal]]
  refine lt_of_eq_of_lt (sum_congr rfl ?_) (h i)
  intro j hj
  simp [algebraMap_eq_diagonal, diagonal_apply_ne _ (mem_erase.mp hj).1.symm]

/-- lin.positive.gershgorin.proof -/
theorem discs (A : Matrix ι ι ℂ) (z : ℂ) (hz : z ∈ spectrum ℂ A) :
    (∃ i, ‖z - A i i‖ ≤ ∑ j ∈ univ.erase i, ‖A i j‖) ∧
    (∃ i, ‖z - A i i‖ ≤ ∑ j ∈ univ.erase i, ‖A j i‖) := by
  refine ⟨rows A z hz, rows Aᵀ z ?_⟩
  rwa [mem_spectrum_iff_isRoot_charpoly, charpoly_transpose, ← mem_spectrum_iff_isRoot_charpoly]

open Arche.Lessons.CharPoly.Companion

/-- x.lin.positive.root-bound.solution -/
theorem rootBound {n : ℕ} (f : ℂ[X]) (hf : f.Monic) (hd : f.natDegree = n+1)
    (z : ℂ) (hz : f.IsRoot z) :
    ‖z‖ ≤ max 1 (∑ i : Fin (n+1), ‖f.coeff i.val‖) := by
  have ev : z ∈ spectrum ℂ (shift n f) := by
    rwa [mem_spectrum_iff_isRoot_charpoly, (companion f hf hd).1]
  obtain ⟨i,hi⟩ := (discs _ _ ev).2
  have full : ‖z‖ ≤ ∑ j, ‖shift n f j i‖ := by
    rw [← add_sum_erase _ _ (mem_univ i), add_comm]
    exact (norm_le_norm_sub_add z _).trans (add_le_add_left hi _)
  revert full
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [shift]; exact Or.inr
  · simp [shift, apply_ite (fun x : ℂ => ‖x‖)]; exact Or.inl
end Arche.Lessons.Positive.Discs
