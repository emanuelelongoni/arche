import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Never

lemma cutoff (t : ℝ) (ht : t ≤ 1) :
    (0.05 < (1-t)^100 ↔ t < 1 - (0.05 : ℝ) ^ (1 / 100 : ℝ)) ∧
    ((1-t)^100 < 0.05 ↔ 1 - (0.05 : ℝ) ^ (1 / 100 : ℝ) < t) := by
  let c := (0.05 : ℝ) ^ (1 / 100 : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have eq : c ^ 100 = 0.05 := by
    simpa [c, one_div] using Real.rpow_inv_natCast_pow (x := (0.05 : ℝ)) (n := 100)
      (by norm_num) (by decide)
  change (0.05 < (1-t)^100 ↔ t < 1 - c) ∧ ((1-t)^100 < 0.05 ↔ 1 - c < t)
  rw [← eq, pow_lt_pow_iff_left₀ hc (sub_nonneg.mpr ht) (by decide),
    pow_lt_pow_iff_left₀ (sub_nonneg.mpr ht) hc (by decide)]
  constructor <;> constructor <;> intro <;> linarith

lemma three {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 3 / (n:ℝ) ≤ t) (h : t ≤ 1) :
    (1-t)^n < 0.05 := by
  have hnt := (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp ht
  calc
    (1-t)^n ≤ (Real.exp (-t))^n :=
      pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith [Real.add_one_le_exp (-t)]) _
    _ = Real.exp (n * (-t)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by nlinarith)
    _ < 0.05 := by
      have key : 20 < Real.exp 3 := by
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by simp
        rw [h3]
        exact lt_of_lt_of_le (by norm_num : (20 : ℝ) < 2.7182818283 ^ 3)
          (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact key

theorem certificate :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (0.05 < (1-t)^100 ↔ t < 1 - (0.05 : ℝ) ^ (1 / 100 : ℝ))) ∧
    (0.0295 < 1 - (0.05 : ℝ) ^ (1 / 100 : ℝ) ∧ 1 - (0.05 : ℝ) ^ (1 / 100 : ℝ) < 0.0296) ∧
    ∀ n : ℕ, 0 < n → ∀ t : ℝ, 3 / (n:ℝ) ≤ t → t ≤ 1 → (1-t)^n < 0.05 := by
  refine ⟨fun t _ ht => (cutoff t ht).1, ⟨?_,?_⟩, fun _ hn _ ht h => three hn ht h⟩
  · exact (cutoff 0.0295 (by norm_num)).1.mp (by norm_num)
  · exact (cutoff 0.0296 (by norm_num)).2.mp (by norm_num)

end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Never
