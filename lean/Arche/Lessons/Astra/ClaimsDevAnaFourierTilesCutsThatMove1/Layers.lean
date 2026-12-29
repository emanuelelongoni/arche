import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Layers

noncomputable section

def term (a : ℝ) (n : ℤ) : ℝ := min ((2 : ℝ) ^ n * a) ((2 : ℝ) ^ (-n))

theorem layer_sum (a : ℝ) (ha : 0 < a) :
    Summable (term a) ∧ (∑' n : ℤ, term a n) < 4 * Real.sqrt a := by
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hsq : s ^ 2 = a := Real.sq_sqrt ha.le
  obtain ⟨q, hq⟩ := exists_mem_Ico_zpow (inv_pos.mpr hs) (by norm_num : (1 : ℝ) < 2)
  have hlo : (2 : ℝ) ^ q ≤ s⁻¹ := hq.1
  have hhi : s⁻¹ < (2 : ℝ) ^ (q + 1) := hq.2
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight q)
  let f (z : ℤ) := term a (e z)
  have he (z : ℤ) : e z = q - z := by simp [e]; ring
  have hl (n : ℕ) : f n ≤ ((2 : ℝ) ^ q * a) * (1 / 2 : ℝ) ^ n := by
    refine (min_le_left _ _).trans_eq ?_
    change (2 : ℝ) ^ e (n : ℤ) * a = 2 ^ q * a * (1 / 2) ^ n
    rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
      one_div, inv_pow]
    ring
  have hr (n : ℕ) : f (-(n + 1)) ≤ ((2 : ℝ) ^ (-q - 1)) * (1 / 2 : ℝ) ^ n := by
    refine (min_le_right _ _).trans_eq ?_
    change (2 : ℝ) ^ (-e (-(n + 1))) = (2 : ℝ) ^ (-q - 1) * (1 / 2 : ℝ) ^ n
    rw [he, show -(q - -((n : ℤ) + 1)) = (-q - 1) - n by ring,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      div_eq_mul_inv, one_div, inv_pow]
  have geom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have summationL := geom.mul_left ((2 : ℝ) ^ q * a)
  have summationR := geom.mul_left ((2 : ℝ) ^ (-q - 1))
  have nonneg (n : ℤ) : 0 ≤ f n := le_min (by positivity) (by positivity)
  have sl : Summable (fun n : ℕ => f n) := summationL.summable.of_nonneg_of_le (fun n => nonneg n) hl
  have sr : Summable (fun n : ℕ => f (-(n + 1))) :=
    summationR.summable.of_nonneg_of_le (fun n => nonneg _) hr
  have sum_left := Summable.tsum_le_tsum hl sl summationL.summable
  have sum_right := Summable.tsum_le_tsum hr sr summationR.summable
  rw [summationL.tsum_eq] at sum_left
  rw [summationR.tsum_eq] at sum_right
  have le : (2 : ℝ) ^ q * a ≤ s := by
    rw [← hsq]
    calc
      _ ≤ s⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
      _ = s := by field_simp
  have lt : (2 : ℝ) ^ (-q - 1) * 2 < 2 * s := by
    have hh := (inv_lt_inv₀ (by positivity : 0 < (2 : ℝ) ^ (q + 1)) (inv_pos.mpr hs)).2 hhi
    rw [inv_inv, ← zpow_neg] at hh
    have eq : -(q + 1) = -q - 1 := by ring
    rw [eq] at hh
    linarith
  refine ⟨e.summable_iff.mp (sl.of_nat_of_neg_add_one sr), ?_⟩
  rw [← e.tsum_eq (term a)]
  change (∑' z : ℤ, f z) < 4 * s
  rw [tsum_of_nat_of_neg_add_one sl sr]
  linarith

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Layers
