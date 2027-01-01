import Mathlib

open Real
open scoped BigOperators

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Bounds

noncomputable section

private def sum26 (x : ℝ) : ℝ := ∑ m ∈ Finset.range 26, x^m/m.factorial

private def upper26 (x : ℝ) : ℝ :=
  sum26 x + x^26 * ((26 : ℝ) + 1) / (((26 : ℕ).factorial : ℝ) * 26)

private theorem exp_between {x xl xu yl yu : ℝ}
    (hxl : 0 ≤ xl) (hxu : xu ≤ 1) (hx : xl ≤ x ∧ x ≤ xu)
    (hyl : 0 ≤ yl) (hl : yl ≤ sum26 xl) (hu : upper26 xu ≤ yu) :
    yl^32 ≤ exp (32*x) ∧ exp (32*x) ≤ yu^32 := by
  have he : exp (32*x) = exp x ^ 32 := by
    simpa [nsmul_eq_mul] using Real.exp_nsmul x 32
  have hl' : yl ≤ exp x :=
    (hl.trans (sum_le_exp_of_nonneg hxl 26)).trans (exp_le_exp.mpr hx.1)
  have hsum : exp xu ≤ upper26 xu := by
    simpa only [upper26, sum26, Nat.cast_ofNat] using
      Real.exp_bound' (hxl.trans (hx.1.trans hx.2)) hxu (show (0 : ℕ) < 26 by decide)
  have hu' : exp x ≤ yu := (exp_le_exp.mpr hx.2).trans (hsum.trans hu)
  rw [he]
  exact ⟨pow_le_pow_left₀ hyl hl' 32, pow_le_pow_left₀ (exp_pos x).le hu' 32⟩

private theorem scale43 :
    (0.64377502169730812830799 : ℝ) ≤ π*sqrt 43/32 ∧
    π*sqrt 43/32 ≤ 0.64377502169730812831006 := by
  have hl : (6.5574385243020006523441 : ℝ) ≤ sqrt 43 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : sqrt 43 ≤ 6.5574385243020006523442 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₁ := mul_le_mul pi_gt_d20.le hl (by norm_num) pi_pos.le
  have h₂ := mul_le_mul pi_lt_d20.le hu (sqrt_nonneg _) (by norm_num)
  constructor <;> linarith

private theorem scale67 :
    (0.80359512922360436243677 : ℝ) ≤ π*sqrt 67/32 ∧
    π*sqrt 67/32 ≤ 0.80359512922360436243935 := by
  have hl : (8.1853527718724499699537 : ℝ) ≤ sqrt 67 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : sqrt 67 ≤ 8.1853527718724499699538 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₁ := mul_le_mul pi_gt_d20.le hl (by norm_num) pi_pos.le
  have h₂ := mul_le_mul pi_lt_d20.le hu (sqrt_nonneg _) (by norm_num)
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
private theorem d43 : (884736743.99977 : ℝ) < exp (π*sqrt 43) ∧
    exp (π*sqrt 43) < 884736743.99978 := by
  have h := exp_between (by norm_num) (by norm_num) scale43
    (yl := 1.903653665967344251547453) (yu := 1.903653665967344251551397)
    (by norm_num)
    (by norm_num [sum26, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [upper26, sum26, Finset.sum_range_succ, Nat.factorial_succ])
  rw [show 32*(π*sqrt 43/32) = π*sqrt 43 by ring] at h
  exact ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

set_option maxHeartbeats 1500000 in
private theorem d67 : (147197952743.9999986 : ℝ) < exp (π*sqrt 67) ∧
    exp (π*sqrt 67) < 147197952743.9999987 := by
  have h := exp_between (by norm_num) (by norm_num) scale67
    (yl := 2.233556435481190553291143) (yu := 2.233556435481190553296909)
    (by norm_num)
    (by norm_num [sum26, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [upper26, sum26, Finset.sum_range_succ, Nat.factorial_succ])
  rw [show 32*(π*sqrt 67/32) = π*sqrt 67 by ring] at h
  exact ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

theorem smaller_sisters :
    ((884736743.99977 : ℝ) < exp (π*sqrt 43) ∧ exp (π*sqrt 43) < 884736743.99978) ∧
    ((147197952743.9999986 : ℝ) < exp (π*sqrt 67) ∧ exp (π*sqrt 67) < 147197952743.9999987) :=
  ⟨d43, d67⟩

end

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Bounds
