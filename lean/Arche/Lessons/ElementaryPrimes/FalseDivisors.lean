import Mathlib
import Arche.Lessons.ElementaryPrimes.HardyRamanujan

/-! The average number of divisors is not typical: nt.elementary-primes.false-divisors.witness. -/

namespace Arche.Lessons.ElementaryPrimes.FalseDivisors
open Finset Real Filter Topology
open HardyRamanujan (share share_omega share_Omega tendsto_L one_lt_log)
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section

/-- A number has at most `2 ^ Ω(n)` divisors, since `k + 1 ≤ 2 ^ k` for each exponent `k`. -/
lemma divisors_le {n : ℕ} (hn : n ≠ 0) : n.divisors.card ≤ 2 ^ Ω n := by
  rw [Nat.card_divisors hn, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p _ => Nat.lt_two_pow_self

/-- `6/5 · ln 2 < 0.84`. -/
lemma exponent_lt : 6 / 5 * log 2 < 0.84 := by
  have := log_two_lt_d9
  linarith

/-- The share of the `n ≤ x` with `τ(n) ≥ ½ ln x` tends to `0`. -/
theorem share_tendsto : Tendsto (fun x : ℝ =>
    (((Icc 1 ⌊x⌋₊).filter fun n => 1 / 2 * log x ≤ (n.divisors.card : ℝ)).card : ℝ) / x)
      atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by positivity) ?_
    (share_Omega (ε := 1 / 5) (by norm_num))
  have small : Tendsto (fun x : ℝ => (log x) ^ ((0.84:ℝ) - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 0.16) (by norm_num)).comp tendsto_log_atTop
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]
    norm_num
  filter_upwards [eventually_ge_atTop (3:ℝ),
    small.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with x hx hs
  have hl := one_lt_log hx
  have hl0 : 0 < log x := by linarith
  unfold share
  gcongr with n hn
  intro h
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  by_contra hc
  have h1 : (Ω n : ℝ) ≤ 6 / 5 * log (log x) := by
    have := (abs_le.mp (not_lt.mp hc)).2
    linarith
  have h2 : (n.divisors.card : ℝ) ≤ (2:ℝ) ^ (Ω n : ℝ) := by
    rw [rpow_natCast]
    exact_mod_cast divisors_le hn0
  have h3 : (2:ℝ) ^ (Ω n : ℝ) ≤ (log x) ^ (6 / 5 * log 2) := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (le_of_eq ?_)
    rw [rpow_def_of_pos two_pos, rpow_def_of_pos hl0]
    congr 1
    ring
  have h4 : (log x) ^ (6 / 5 * log 2) < (log x) ^ (0.84:ℝ) :=
    rpow_lt_rpow_of_exponent_lt hl exponent_lt
  have h5 : (log x) ^ (0.84:ℝ) < 1 / 2 * log x := by
    rw [rpow_sub hl0, rpow_one, div_lt_iff₀ hl0] at hs
    exact hs
  linarith

/-- nt.elementary-primes.false-divisors.witness. The claim, with its quantifiers as stated, is
false, and the share of the numbers with at least `½ ln x` divisors even tends to `0`. -/
theorem false_divisors :
    (¬ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ((Icc 1 ⌊x⌋₊).card : ℝ) / 2 ≤
      ((Icc 1 ⌊x⌋₊).filter fun n => 1 / 2 * log x ≤ (n.divisors.card : ℝ)).card) ∧
    Tendsto (fun x : ℝ =>
      (((Icc 1 ⌊x⌋₊).filter fun n => 1 / 2 * log x ≤ (n.divisors.card : ℝ)).card : ℝ) / x)
        atTop (𝓝 0) := by
  refine ⟨?_, share_tendsto⟩
  rintro ⟨X, hX⟩
  obtain ⟨x, h1, h2, h3⟩ := ((share_tendsto.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / 4 by norm_num))).and ((eventually_ge_atTop X).and
      (eventually_ge_atTop (3:ℝ)))).exists
  have h := hX x h2
  rw [div_lt_iff₀ (by linarith)] at h1
  have := Nat.lt_floor_add_one x
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  linarith

/-- A number has at least `2 ^ ω(n)` divisors. -/
lemma le_divisors {n : ℕ} (hn : n ≠ 0) : 2 ^ ω n ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
    ← List.card_toFinset, ← prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  have := (Nat.mem_primeFactors.mp hp)
  have := this.1.factorization_pos_of_dvd hn this.2.1
  omega

lemma two_rpow {x : ℝ} (hx : 3 ≤ x) (c : ℝ) :
    (2:ℝ) ^ (c * log (log x)) = (log x) ^ (c * log 2) := by
  rw [rpow_def_of_pos two_pos, rpow_def_of_pos (by linarith [one_lt_log hx])]
  congr 1
  ring

/-- The paragraph "What is true": for almost all `n ≤ x` the number of divisors lies between
`(ln x)^((1-ε) ln 2)` and `(ln x)^((1+ε) ln 2)`. -/
theorem typical {ε : ℝ} (he : 0 < ε) : Tendsto (fun x : ℝ =>
    (((Icc 1 ⌊x⌋₊).filter fun n => ¬ ((log x) ^ ((1 - ε) * log 2) ≤ (n.divisors.card : ℝ) ∧
      (n.divisors.card : ℝ) ≤ (log x) ^ ((1 + ε) * log 2))).card : ℝ) / x) atTop (𝓝 0) := by
  have t := (share_omega he).add (share_Omega he)
  rw [add_zero] at t
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by positivity) ?_ t
  filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx
  unfold share
  rw [← add_div]
  gcongr
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (le_trans (card_le_card fun n hn => ?_) (card_union_le _ _))
  obtain ⟨hn, h⟩ := mem_filter.mp hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  by_contra hc
  simp only [mem_union, mem_filter, hn, true_and, not_or, not_lt] at hc
  refine h ⟨?_, ?_⟩
  · rw [← two_rpow hx]
    have h1 : (1 - ε) * log (log x) ≤ (ω n : ℝ) := by linarith [(abs_le.mp hc.1).1]
    refine (rpow_le_rpow_of_exponent_le (by norm_num) h1).trans ?_
    rw [rpow_natCast]
    exact_mod_cast le_divisors hn0
  · rw [← two_rpow hx]
    have h1 : (Ω n : ℝ) ≤ (1 + ε) * log (log x) := by linarith [(abs_le.mp hc.2).2]
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num) h1)
    rw [rpow_natCast]
    exact_mod_cast divisors_le hn0

end
end Arche.Lessons.ElementaryPrimes.FalseDivisors
