import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Guarantee

noncomputable def bound (κ : ℝ) (n : ℕ) :=
  2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1))^n

lemma compare (K n : ℕ) :
    bound 10000 n ≤ bound 100 K ↔ (99/101 : ℝ)^n ≤ (9/11 : ℝ)^K := by
  have a : Real.sqrt 100 = 10 := by norm_num
  have b : Real.sqrt 10000 = 100 := by norm_num
  unfold bound
  rw [a,b]
  norm_num

set_option maxRecDepth 8192
set_option exponentiation.threshold 500
lemma too_few (K n : ℕ) (hk : 0 < K) (hn : 40*n ≤ 401*K) :
    ¬ bound 10000 n ≤ bound 100 K := by
  rw [compare, not_le]
  have h : (9/11 : ℝ)^40 < (99/101 : ℝ)^401 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 40 (by positivity)
  rw [← pow_mul, mul_comm K, ← pow_mul (99/101 : ℝ), mul_comm n, pow_mul (9/11 : ℝ)]
  exact (pow_lt_pow_left₀ h (by positivity) hk.ne').trans_le
    (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)

lemma enough (K n : ℕ) (hn : 251*K ≤ 25*n) :
    bound 10000 n ≤ bound 100 K := by
  rw [compare]
  have h : (99/101 : ℝ)^251 ≤ (9/11 : ℝ)^25 := by norm_num
  apply le_of_pow_le_pow_left₀ (show (25:ℕ) ≠ 0 by decide) (by positivity)
  rw [← pow_mul, mul_comm n, ← pow_mul, mul_comm K, pow_mul (9/11 : ℝ)]
  refine le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

theorem guaranteed_steps (K : ℕ) (hk : 0 < K) :
    (¬ bound 10000 (10*K) ≤ bound 100 K) ∧
    ∃ n : ℕ, IsLeast {j | bound 10000 j ≤ bound 100 K} n ∧
      401*K < 40*n ∧ 25*n < 251*K + 25 := by
  have h : ∃ n, bound 10000 n ≤ bound 100 K := ⟨(251*K+24)/25, enough _ _ (by omega)⟩
  have ub := Nat.find_min' h (enough K ((251*K+24)/25) (by omega))
  exact ⟨too_few _ _ hk (by omega), Nat.find h,
    ⟨Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩,
    lt_of_not_ge (fun e => too_few K _ hk e (Nat.find_spec h)), by omega⟩

/-- With s = √κ, the exact real number of steps for a factor exp(-1)
is within half a step of s/2. -/
theorem one_e (s : ℝ) (hs : 1 < s) :
    let q := (s-1)/(s+1)
    let steps := 1 / Real.log ((s+1)/(s-1))
    q - (1 - 2/s) = 2/(s*(s+1)) ∧ q ^ steps = Real.exp (-1) ∧
    (s-1)/2 ≤ steps ∧ steps ≤ (s+1)/2 := by
  have ha : 0 < s-1 := by linarith
  have hb : 0 < s+1 := by linarith
  have hc : 0 < s := by linarith
  have hr : 1 < (s+1)/(s-1) := by rw [lt_div_iff₀ ha]; linarith
  have hl := Real.log_pos hr
  have hu := Real.log_le_sub_one_of_pos (zero_lt_one.trans hr)
  have hd := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans hr)
  rw [inv_div] at hd
  dsimp only
  refine ⟨by field_simp; ring, ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (div_pos ha hb),
        show Real.log ((s-1)/(s+1)) = -Real.log ((s+1)/(s-1)) by rw [← Real.log_inv, inv_div]]
    field_simp
  · rw [le_div_iff₀ hl]
    have := (le_div_iff₀ ha).mp (show Real.log ((s+1)/(s-1)) ≤ 2/(s-1) from
      hu.trans_eq (by field_simp; ring))
    linarith
  · rw [div_le_iff₀ hl]
    have := (div_le_iff₀ hb).mp (show 2/(s+1) ≤ Real.log ((s+1)/(s-1)) from
      le_trans (by field_simp; linarith) hd)
    linarith

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Guarantee
