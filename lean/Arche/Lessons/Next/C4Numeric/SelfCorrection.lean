import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

/-!
`lin.numeric.self-correction`: a repetition forgets its own errors.
-/

set_option autoImplicit false

open Finset
namespace Arche.Lessons.Next.C4Numeric.SelfCorrection

/-- Step 2: the recursion `d_{k+1} ≤ q d_k + η`, first with the finite geometric sum. -/
lemma unroll {q η : ℝ} (h0 : 0 ≤ q) {d : ℕ → ℝ} (hd : ∀ k, d (k + 1) ≤ q * d k + η) (k : ℕ) :
    d k ≤ q ^ k * d 0 + η * ∑ i ∈ range k, q ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc d (k + 1) ≤ q * d k + η := hd k
      _ ≤ q * (q ^ k * d 0 + η * ∑ i ∈ range k, q ^ i) + η := by gcongr
      _ = q ^ (k + 1) * d 0 + η * ∑ i ∈ range (k + 1), q ^ i := by
        rw [sum_range_succ', mul_add, mul_add, mul_sum, mul_sum, mul_sum]
        simp only [pow_succ', pow_zero, mul_one]
        rw [← add_assoc, mul_assoc]
        congr 2
        exact sum_congr rfl fun i _ => by ring

/-- lin.numeric.self-correction.proof -/
theorem selfCorrection {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (G : V →ₗ[𝕜] V) {q η : ℝ} (h0 : 0 ≤ q) (hq : q < 1) (hG : ∀ x, ‖G x‖ ≤ q * ‖x‖)
    {x c : V} (hx : x = G x + c) (y e : ℕ → V) (hy : ∀ k, y (k + 1) = G (y k) + c + e k)
    (he : ∀ k, ‖e k‖ ≤ η) (k : ℕ) :
    ‖y k - x‖ ≤ q ^ k * ‖y 0 - x‖ + η / (1 - q) := by
  -- Step 1
  have s1 (k : ℕ) : ‖y (k + 1) - x‖ ≤ q * ‖y k - x‖ + η := by
    have : y (k + 1) - x = G (y k - x) + e k := by
      conv_lhs => rw [hy k, hx]
      rw [map_sub]
      abel
    rw [this]
    exact norm_add_le_of_le (hG _) (he k)
  -- Step 2
  have hη : 0 ≤ η := (norm_nonneg _).trans (he 0)
  have pos : 0 < 1 - q := sub_pos.mpr hq
  have sum : ∑ i ∈ range k, q ^ i ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ pos, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg h0 k)
  calc ‖y k - x‖ ≤ q ^ k * ‖y 0 - x‖ + η * ∑ i ∈ range k, q ^ i :=
        unroll h0 (d := fun k => ‖y k - x‖) s1 k
    _ ≤ q ^ k * ‖y 0 - x‖ + η / (1 - q) := by
        rw [div_eq_mul_one_div]
        gcongr

end Arche.Lessons.Next.C4Numeric.SelfCorrection
