import Arche.Lessons.SingularValues.Consequences

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Triangular

open Arche.Lessons.SingularValues.Existence Arche.Lessons.SingularValues.Consequences
open Matrix Finset

/-- Write the dimension as n + 2. -/
def T (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  of fun i j => if i = j then 1 else if i < j then -1 else 0

/-- The natural subtraction leaves two copies of 1 at the end. -/
def x (n : ℕ) (i : Fin (n+2)) : ℝ := 2 ^ (n - i.val)

private lemma tail_set {n : ℕ} (i : Fin (n+1)) :
    Ioi i.castSucc = Ici i.succ := by
  ext j
  simp [Fin.lt_def, Fin.le_def]

private lemma tail_sum (n : ℕ) (i : Fin (n+2)) :
    ∑ j ∈ Ici i, x n j = 2 ^ (n+1-i.val) := by
  induction i using Fin.reverseInduction with
  | last =>
    have e : Ici (Fin.last (n+1)) = {Fin.last (n+1)} := by
      ext j
      simp only [mem_Ici, mem_singleton]
      exact ⟨fun h => le_antisymm (Fin.le_last _) h, by rintro rfl; exact le_rfl⟩
    simp [e, x]
  | cast i ih =>
    have e : Ici i.castSucc = insert i.castSucc (Ioi i.castSucc) := by
      ext j
      simp [le_iff_eq_or_lt, eq_comm]
    rw [e, sum_insert (by simp), tail_set, ih, x, Fin.val_castSucc, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub, show n+1-i.val = n-i.val+1 by omega, pow_succ]
    ring

private lemma image (n : ℕ) :
    T n *ᵥ x n = Function.update (0 : Fin (n+2) → ℝ) (Fin.last (n+1)) 1 := by
  funext i
  have row : (T n *ᵥ x n) i = x n i - ∑ j ∈ Ioi i, x n j := by
    have e : Ioi i = univ.filter (i < ·) := by ext; simp
    rw [e, sum_filter, ← show (∑ j, if i = j then x n j else 0) = x n i by simp,
      ← sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j; simp [T]
    by_cases hlt : i < j <;> simp [T, h, hlt]
  rw [row]
  cases i using Fin.lastCases with
  | last =>
    have e : Ioi (Fin.last (n+1)) = ∅ := by
      ext j
      simp [not_lt.mpr (Fin.le_last j)]
    simp [e, x]
  | cast i =>
    rw [tail_set, tail_sum]
    simp [x]

/-- The same vector certifies the small last singular value and the exact corner perturbation. -/
theorem certificate (n : ℕ) :
    T n *ᵥ x n = Function.update (0 : Fin (n+2) → ℝ) (Fin.last (n+1)) 1 ∧
    (T n).det = 1 ∧
    (T n - Matrix.single (Fin.last (n+1)) 0 ((2 : ℝ)^n)⁻¹) *ᵥ x n = 0 ∧
    Nonempty (SVD (T n).toEuclideanLin (n+2) (n+2)) ∧
    ∀ d : SVD (T n).toEuclideanLin (n+2) (n+2),
      d.σ (Fin.last (n+1)) ≤ ((2 : ℝ)^n)⁻¹ := by
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+2))) = n+2 :=
    finrank_euclideanSpace_fin
  obtain ⟨d₀, -⟩ := spectral (T n).toEuclideanLin dim dim
  refine ⟨image n, ?_, ?_, ⟨d₀⟩, fun d => ?_⟩
  · have upper : (T n).IsUpperTriangular := by
      intro i j h
      change j < i at h
      simp [T, h.ne', h.not_gt]
    rw [det_of_isUpperTriangular upper]
    simp [T]
  · rw [sub_mulVec, single_mulVec, image, show x n 0 = 2^n by simp [x],
      inv_mul_cancel₀ (by positivity), sub_self]
  · let v : EuclideanSpace ℝ (Fin (n+2)) := WithLp.toLp 2 (x n)
    have hv : (2 : ℝ)^n ≤ ‖v‖ := by
      simpa [v, x] using PiLp.norm_apply_le v 0
    have hTv : ‖(T n).toEuclideanLin v‖ = 1 := by
      change ‖(WithLp.toLp 2 (T n *ᵥ x n) : EuclideanSpace ℝ (Fin (n+2)))‖ = 1
      rw [image, EuclideanSpace.norm_eq]
      simp [Function.update_apply]
    have bound : d.σ (Fin.last (n+1)) * ‖v‖ ≤ ‖(T n).toEuclideanLin v‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow, lengthSq d.v d.σ (gram d), ← d.v.sum_sq_norm_inner_right v, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (d.nn _) (d.anti (Fin.le_last i)) _) (sq_nonneg _)
    rw [← one_div, le_div_iff₀ (by positivity), ← hTv]
    exact (mul_le_mul_of_nonneg_left hv (d.nn _)).trans bound

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Triangular
