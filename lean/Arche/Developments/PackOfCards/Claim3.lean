import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Real Filter Set
open scoped Topology Nat

namespace Arche.Developments.PackOfCards.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.series.stirling.pack-of-cards`, stated in the section
"Up to one number" and in its exercise "The rest settles down".

`R n` is the quotient `n! / (√n (n/e)^n)`.
-/

/-- The claim `m3`. -/
theorem certificate :
    -- the function `q`: its pieces, continuity, slope and bounds
    (∀ (k : ℤ) (x : ℝ), k ≤ x → x ≤ k + 1 → q x = (x - k) * (x - k - 1) / 2) ∧
    Continuous q ∧
    (∀ x : ℝ, (∀ k : ℤ, x ≠ k) → HasDerivAt q (s x) x) ∧
    (∀ x : ℝ, -(1 / 8) ≤ q x ∧ q x ≤ 0) ∧
    -- the logarithm of `n!`
    (∀ n : ℕ, 1 ≤ n →
      log (n ! : ℝ) = n * log n - n + 1 + log n / 2 + ∫ x in (1 : ℝ)..n, s x / x) ∧
    -- integration by parts: the ends give nothing
    (∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..n, s x / x = ∫ x in (1 : ℝ)..n, q x / x ^ 2) ∧
    -- the integral falls
    (∀ n m : ℕ, 1 ≤ n → n < m →
      ∫ x in (1 : ℝ)..m, q x / x ^ 2 < ∫ x in (1 : ℝ)..n, q x / x ^ 2) ∧
    -- it has a limit `L`, and the quotient goes to `C = e^(1 + L)`
    ∃ L C : ℝ,
      Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, q x / x ^ 2) atTop (𝓝 L) ∧
      (∀ n : ℕ, 1 ≤ n → L < ∫ x in (1 : ℝ)..n, q x / x ^ 2 ∧
        ∫ x in (1 : ℝ)..n, q x / x ^ 2 ≤ L + 1 / (8 * n)) ∧
      C = exp (1 + L) ∧
      (∀ n : ℕ, R n = (n ! : ℝ) / (√n * ((n : ℝ) / exp 1) ^ n)) ∧
      Tendsto R atTop (𝓝 C) ∧
      (∀ n : ℕ, 1 ≤ n → 1 < R n / C ∧ R n / C ≤ exp (1 / (8 * n))) ∧
      -- for the cards, less than three in a thousand
      R 52 / C < 1.003 ∧
      -- the bounds for `C`
      (exp (7 / 8) ≤ C ∧ C ≤ exp 1) ∧ (2.39 < C ∧ C < 2.72) := by
  refine ⟨fun k x h1 h2 => q_eq k ⟨h1, h2⟩, q_continuous, fun x => q_slope, q_bounds,
    log_factorial, fun n hn => (s_int n hn).2, fun n m hn h => A_anti hn h, ?_⟩
  obtain ⟨L, hL, hb⟩ := A_limit
  have ratio : ∀ n : ℕ, 1 ≤ n → R n / exp (1 + L) = exp (A n - L) := by
    intro n hn
    rw [R_eq n hn, ← exp_sub]
    congr 1
    ring
  have quot : ∀ n : ℕ, 1 ≤ n →
      1 < R n / exp (1 + L) ∧ R n / exp (1 + L) ≤ exp (1 / (8 * n)) := by
    intro n hn
    rw [ratio n hn]
    exact ⟨one_lt_exp_iff.2 (sub_pos.2 (hb n hn).1), exp_le_exp.2 (by linarith [(hb n hn).2])⟩
  have b1 := hb 1 le_rfl
  rw [A_one] at b1
  norm_num at b1
  have lo : exp (7 / 8) ≤ exp (1 + L) := exp_le_exp.2 (by linarith)
  have hi : exp (1 + L) ≤ exp 1 := exp_le_exp.2 (by linarith)
  refine ⟨L, _, hL, hb, rfl, fun _ => rfl, ?_, quot, ?_, ⟨lo, hi⟩, lt_of_lt_of_le ?_ lo,
    hi.trans_lt (exp_one_lt_d9.trans (by norm_num))⟩
  · apply ((hL.const_add 1).rexp).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (R_eq n hn).symm
  · refine (quot 52 (by norm_num)).2.trans_lt ?_
    have h := exp_bound_div_one_sub_of_interval (x := 1 / (8 * ((52 : ℕ) : ℝ)))
      (by norm_num) (by norm_num)
    exact h.trans_lt (by norm_num)
  · -- `2.39 ^ 8 < e ^ 7`
    have h : (2.39 : ℝ) ^ 8 < exp (7 / 8) ^ 8 := by
      rw [← exp_natCast_mul, show ((8 : ℕ) : ℝ) * (7 / 8) = ((7 : ℕ) : ℝ) * 1 by norm_num, exp_natCast_mul]
      calc (2.39 : ℝ) ^ 8 < 2.7182818283 ^ 7 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7
    exact lt_of_pow_lt_pow_left₀ 8 (exp_pos _).le h

end Arche.Developments.PackOfCards.Claim3
