import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Signs

namespace Arche.Lessons.Astra.ProbLine2.Signs

open Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Signs
open scoped Matrix
noncomputable section

def prob (E : ℝ → ℝ → Prop) : ℝ := by
  classical
  exact ∑ x ∈ outcomes, ∑ y ∈ outcomes, if E x y then joint x y else 0

def fit (m x y : ℝ) : ℝ × ℝ :=
  let avg := ((m + x) + (m + y)) / 2
  (avg, avg)

def loss (m x y b : ℝ) := ((m + x) - b)^2 + ((m + y) - b)^2

/-- Least squares for the single design column (1,1). -/
lemma fit_unique (m x y b : ℝ) :
    (loss m x y b ≤ residualSq m x y ↔ (b, b) = fit m x y) ∧
    residualSq m x y = ((m + x) - (m + y))^2 / 2 := by
  have split : loss m x y b = residualSq m x y +
      2 * (b - ((m + x) + (m + y)) / 2)^2 := by unfold loss residualSq; ring
  constructor
  · rw [split, fit, Prod.mk.injEq, and_self]
    constructor
    · intro h
      by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    · intro h
      rw [h, sub_self]
      simp
  · unfold residualSq; ring

/-- For any symmetric idempotent projection and error covariance σ² I,
the covariance between the fit and the residual vector is zero. -/
lemma cross_covariance {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (hs : Pᵀ = P) (hp : P * P = P) :
    P * (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 - P)ᵀ = 0 := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, hs, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, mul_sub, mul_one, hp, sub_self, smul_zero]

theorem certificate (m : ℝ) :
    Module.finrank ℝ (Submodule.span ℝ ({(1,1)} : Set (ℝ × ℝ))) = 1 ∧
    (∑ x ∈ outcomes, ∑ y ∈ outcomes, joint x y) = 1 ∧
    (∀ x ∈ outcomes, (∑ y ∈ outcomes, joint x y) = 1/2) ∧
    (∀ y ∈ outcomes, (∑ x ∈ outcomes, joint x y) = 1/2) ∧
    (∀ x ∈ outcomes, ∀ y ∈ outcomes, joint x y = (1/2) * (1/2)) ∧
    (∑ x ∈ outcomes, x * (1/2)) = 0 ∧ (∑ x ∈ outcomes, x^2 * (1/2)) = 1 ∧
    (∀ x y b, (loss m x y b ≤ residualSq m x y ↔ (b, b) = fit m x y) ∧
      residualSq m x y = ((m + x) - (m + y))^2 / 2) ∧
    (∀ x ∈ outcomes, ∀ y ∈ outcomes, residualSq m x y = if x = y then 0 else 2) ∧
    (∀ x ∈ outcomes, ∀ y ∈ outcomes,
      fit m x y = (m+1, m+1) ↔ x = 1 ∧ y = 1) ∧
    prob (fun x y => residualSq m x y = 0) = 1/2 ∧
    prob (fun x y => fit m x y = (m+1, m+1)) = 1/4 ∧
    prob (fun x y => fit m x y = (m+1, m+1) ∧ residualSq m x y = 0) = 1/4 ∧
    prob (fun x y => fit m x y = (m+1, m+1) ∧ residualSq m x y = 0) ≠
      prob (fun x y => fit m x y = (m+1, m+1)) * prob (fun x y => residualSq m x y = 0) := by
  obtain ⟨total, hx, hy, casesSq, _⟩ := signs m
  have high : ∀ x ∈ outcomes, ∀ y ∈ outcomes,
      fit m x y = (m+1, m+1) ↔ x = 1 ∧ y = 1 := by
    simp only [outcomes, Finset.mem_insert, Finset.mem_singleton, fit, Prod.mk.injEq, and_self]
    rintro x (rfl | rfl) y (rfl | rfl) <;> norm_num <;> linarith
  refine ⟨finrank_span_singleton (by simp), total, hx, hy,
    fun x h y k => by simp [joint, h, k], by norm_num [outcomes], by norm_num [outcomes],
    fit_unique m, casesSq, high, ?_⟩
  unfold prob
  simp +contextual only [high, casesSq]
  norm_num [joint, outcomes]

end
end Arche.Lessons.Astra.ProbLine2.Signs
