import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

set_option autoImplicit false

open Finset Nat Filter Topology

namespace Arche.Developments.TheGenerousBank.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.series.e.the-generous-bank`, stated in the problem
"One win in a million".
-/

/-- The bank that pays `n` times. -/
noncomputable def x (n : ℕ) : ℝ := (1 + 1 / n) ^ n

/-- The same with one factor more. -/
noncomputable def y (n : ℕ) : ℝ := (1 + 1 / n) ^ (n + 1)

/-- The chance to win exactly `k` times in `n` weeks, if one ticket in `n` wins. -/
noncomputable def wins (n k : ℕ) : ℝ := n.choose k * (1 / n) ^ k * (1 - 1 / n) ^ (n - k)

/-- The inequality of the means for `n` factors `a` and one factor 1, strict for `a ≠ 1`. -/
lemma mean (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 ≤ a) (h1 : a ≠ 1) :
    a ^ n < ((n * a + 1) / (n + 1)) ^ (n + 1) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (univ : Finset Bool)
    (fun b => if b then (n : ℝ) / (n + 1) else 1 / (n + 1)) (fun b => if b then a else 1)
    (by intro b _; cases b <;> simp <;> positivity) (by simp; field_simp)
    (by intro b _; cases b <;> simp [ha])).2 ⟨true, by simp, false, by simp, by simpa using h1⟩
  simp only [Fintype.prod_bool, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    Real.one_rpow, mul_one] at h
  have t := pow_lt_pow_left₀ h (Real.rpow_nonneg ha _) (Nat.succ_ne_zero n)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha] at t
  have e : (n : ℝ) / (n + 1) * ((n + 1 : ℕ) : ℝ) = n := by push_cast; field_simp
  rw [Nat.succ_eq_add_one, e, Real.rpow_natCast] at t
  convert t using 2
  field_simp

lemma x_rises (n : ℕ) (hn : 1 ≤ n) : x n < x (n + 1) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have p : (0 : ℝ) < 1 / n := by positivity
  unfold x
  convert mean n hn (1 + 1 / n) (by positivity) (by linarith) using 2
  push_cast
  field_simp

lemma never_rises (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / n : ℝ) ^ n < (1 - 1 / (n + 1 : ℕ)) ^ (n + 1) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have p : (0 : ℝ) < 1 / n := by positivity
  have le : (1 / n : ℝ) ≤ 1 := (div_le_one n0).2 (by exact_mod_cast hn)
  convert mean n hn (1 - 1 / n) (by linarith) (by linarith) using 2
  push_cast
  field_simp
  ring

lemma x_tendsto : Tendsto x atTop (𝓝 (Real.exp 1)) := Real.tendsto_one_add_div_pow_exp 1

lemma x_lt (n : ℕ) (hn : 1 ≤ n) : x n < Real.exp 1 := by
  have mono : StrictMono fun i : ℕ => x (i + 1) :=
    strictMono_nat_of_lt_succ fun i => x_rises (i + 1) (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  exact (mono (Nat.lt_succ_self i)).trans_le
    (mono.monotone.ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 x_tendsto) (i + 1))

lemma never_tendsto : Tendsto (fun n : ℕ => (1 - 1 / n : ℝ) ^ n) atTop (𝓝 (1 / Real.exp 1)) := by
  have h := Real.tendsto_one_add_div_pow_exp (-1)
  rw [Real.exp_neg, ← one_div] at h
  refine h.congr fun n => ?_
  rw [neg_div, ← sub_eq_add_neg]

lemma never_lt (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / n : ℝ) ^ n < 1 / Real.exp 1 := by
  have mono : StrictMono fun i : ℕ => (1 - 1 / (i + 1 : ℕ) : ℝ) ^ (i + 1) :=
    strictMono_nat_of_lt_succ fun i => never_rises (i + 1) (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  exact (mono (Nat.lt_succ_self i)).trans_le
    (mono.monotone.ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 never_tendsto) (i + 1))

/-- `1 - 1/n`, turned over, is `1 + 1/(n-1)`. -/
lemma turned (n : ℕ) (hn : 2 ≤ n) : (1 - 1 / n : ℝ) = (1 + 1 / ((n - 1 : ℕ) : ℝ))⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

lemma once_eq (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (1 / n) * (1 - 1 / n) ^ (n - 1) = 1 / x (n - 1) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel n0, one_mul, turned n hn, inv_pow, x, one_div (_ ^ _)]

/-- The claim `m9`. -/
theorem certificate :
    -- 1. never to win
    (∀ n : ℕ, 2 ≤ n →
      wins n 0 = (1 - 1 / n) ^ n ∧ 1 / (1 - 1 / n : ℝ) ^ n = y (n - 1) ∧
      (1 - 1 / n : ℝ) ^ n < (1 - 1 / (n + 1 : ℕ)) ^ (n + 1) ∧
      (1 - 1 / n : ℝ) ^ n < 1 / Real.exp 1) ∧
    Tendsto (fun n : ℕ => (1 - 1 / n : ℝ) ^ n) atTop (𝓝 (1 / Real.exp 1)) ∧
    -- 2. to win exactly once: this falls, is more than `1/e`, and is likelier than never to win
    (∀ n : ℕ, 2 ≤ n →
      wins n 1 = n * (1 / n) * (1 - 1 / n) ^ (n - 1) ∧
      (n : ℝ) * (1 / n) * (1 - 1 / n) ^ (n - 1) = 1 / x (n - 1) ∧
      1 / x n < 1 / x (n - 1) ∧ 1 / Real.exp 1 < 1 / x (n - 1) ∧
      (1 - 1 / n : ℝ) ^ n < n * (1 / n) * (1 - 1 / n) ^ (n - 1)) ∧
    -- it is `n/(n - 1)` times as likely as never to win
    (∀ n : ℕ, 2 ≤ n → 0 < wins n 0 ∧ wins n 1 = (n : ℝ) / (n - 1) * wins n 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (1 / n) * (1 - 1 / n) ^ (n - 1)) atTop
      (𝓝 (1 / Real.exp 1)) ∧
    -- 3. to win exactly `k` times; the limits add up to 1
    (∀ k : ℕ, Tendsto (fun n : ℕ => wins n k) atTop (𝓝 (1 / (k ! * Real.exp 1)))) ∧
    HasSum (fun k : ℕ => 1 / (k ! * Real.exp 1)) 1 ∧
    -- the digits of `1/e`
    1 / Real.exp 1 ∈ Set.Ico (0.3678 : ℝ) 0.3679 := by
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨fun n hn => ⟨by simp [wins], ?_, never_rises n (by omega), never_lt n (by omega)⟩,
    never_tendsto, fun n hn => ⟨by simp [wins], once_eq n hn, ?_, ?_, ?_⟩, fun n hn => ?_, ?_,
    fun k => ?_, ?_, ?_⟩
  · rw [turned n hn, inv_pow, one_div, inv_inv, y, Nat.sub_add_cancel (by omega)]
  · have h := x_rises (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact one_div_lt_one_div_of_lt (by unfold x; positivity) h
  · exact one_div_lt_one_div_of_lt (by unfold x; positivity) (x_lt (n - 1) (by omega))
  · rw [once_eq n hn]
    exact (never_lt n (by omega)).trans
      (one_div_lt_one_div_of_lt (by unfold x; positivity) (x_lt (n - 1) (by omega)))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have q : (1 - 1 / ((m + 1 : ℕ) : ℝ)) = m / (m + 1) := by push_cast; field_simp; ring
    have w0 : wins (m + 1) 0 = (m / (m + 1) : ℝ) ^ (m + 1) := by simp [wins, ← q]
    have w1 : wins (m + 1) 1 = (m / (m + 1) : ℝ) ^ m := by
      rw [wins, q, Nat.choose_one_right, Nat.add_sub_cancel, pow_one,
        mul_one_div_cancel (by positivity), one_mul]
    rw [w0, w1]
    refine ⟨by positivity, ?_⟩
    rw [pow_succ]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      (x_tendsto.comp (tendsto_sub_atTop_nat 1)) e0.ne'
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (once_eq n hn).symm
  · have r : Tendsto (fun n : ℕ => (n : ℝ) * (1 / n)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have h := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k r
    have e : 1 / ((k ! : ℝ) * Real.exp 1) = Real.exp (-1) * 1 ^ k / k ! := by
      rw [Real.exp_neg, one_pow]
      field_simp
    rw [e]
    exact h
  · have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h.mul_right (Real.exp 1)⁻¹ using 1
    · ext k
      rw [one_pow]
      field_simp
    · field_simp
  · constructor
    · rw [le_div_iff₀ e0]
      linarith [Real.exp_one_lt_d9]
    · rw [div_lt_iff₀ e0]
      linarith [Real.exp_one_gt_d9]

end Arche.Developments.TheGenerousBank.Claim9
