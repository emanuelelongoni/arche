import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Filter Set Topology intervalIntegral

namespace Arche.Lessons.Astra.AnaSeriesOSmallGapsAnalysis1.Logarithm

noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * x ^ (n + 1) / ((n : ℝ) + 1)

noncomputable def partialSum (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, term x k

noncomputable def remainder (x : ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (-t) ^ n / (1 + t)

private lemma above_neg_one {x t : ℝ} (hx : -1 < x) (ht : t ∈ uIcc 0 x) : -1 < t :=
  (lt_min (by norm_num) hx).trans_le ht.1

private lemma integral_log {x : ℝ} (hx : -1 < x) :
    (∫ t in (0 : ℝ)..x, 1 / (1 + t)) = Real.log (1 + x) := by
  have hn (t : ℝ) (ht : t ∈ uIcc 0 x) : 1 + t ≠ 0 := by
    have := above_neg_one hx ht
    linarith
  have hi : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (uIcc 0 x) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) hn
  have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
      HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t :=
    ((hasDerivAt_id t).const_add 1).log (hn t ht)
  simpa using integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable

private lemma integral_term (x : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..x, (-t) ^ n) = term x n := by
  calc
    (∫ t in (0 : ℝ)..x, (-t) ^ n) = ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ n * t ^ n := by
      apply integral_congr
      intro t _
      change (-t) ^ n = (-1 : ℝ) ^ n * t ^ n
      rw [← mul_pow, neg_one_mul]
    _ = _ := by
      rw [integral_const_mul, integral_pow]
      simp [term, mul_div_assoc]

private lemma remainder_step {x : ℝ} (hx : -1 < x) (n : ℕ) :
    remainder x n = term x n + remainder x (n + 1) := by
  have hpow (k : ℕ) : Continuous (fun t : ℝ => (-t) ^ k) := continuous_id.neg.pow k
  have hcont : ContinuousOn (fun t : ℝ => (-t) ^ (n + 1) / (1 + t)) (uIcc 0 x) :=
    (hpow _).continuousOn.div (continuousOn_const.add continuousOn_id) fun t ht => by
      have := above_neg_one hx ht
      linarith
  rw [remainder, ← integral_term, remainder,
    ← integral_add ((hpow n).intervalIntegrable _ _) hcont.intervalIntegrable]
  apply integral_congr
  intro t ht
  have hn : 1 + t ≠ 0 := by
    have := above_neg_one hx ht
    linarith
  change (-t) ^ n / (1 + t) = (-t) ^ n + (-t) ^ (n + 1) / (1 + t)
  rw [pow_succ]
  field_simp [hn]
  ring

private lemma error_eq_remainder {x : ℝ} (hx : -1 < x) (n : ℕ) :
    Real.log (1 + x) - partialSum x n = remainder x n := by
  induction n with
  | zero => simpa [partialSum, remainder] using (integral_log hx).symm
  | succ n ih =>
    simp only [partialSum, sum_range_succ]
    have hs := remainder_step hx n
    change Real.log (1 + x) - (partialSum x n + term x n) = remainder x (n + 1)
    linarith

private lemma error_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |Real.log (1 + x) - partialSum x n| ≤ x ^ (n + 1) / (↑n + 1) := by
  rw [error_eq_remainder (by linarith)]
  unfold remainder
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..x, (-t) ^ n / (1 + t)‖ ≤ ∫ t in (0 : ℝ)..x, t ^ n := by
      apply norm_integral_le_of_norm_le hx
      · exact Eventually.of_forall fun t ht => by
          have ht0 : 0 ≤ t := ht.1.le
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht0,
            abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
          exact div_le_self (pow_nonneg ht0 _) (by linarith)
      · exact (continuous_id.pow n).intervalIntegrable _ _
    _ = _ := by simp [integral_pow]

private lemma error_neg {x : ℝ} (hx : -1 < x) (hx0 : x ≤ 0) (n : ℕ) :
    |Real.log (1 + x) - partialSum x n| ≤ |x| ^ (n + 1) / ((↑n + 1) * (1 + x)) := by
  rw [error_eq_remainder hx]
  unfold remainder
  rw [integral_symm x 0, abs_neg, ← Real.norm_eq_abs]
  calc
    ‖∫ t in x..(0 : ℝ), (-t) ^ n / (1 + t)‖ ≤ ∫ t in x..(0 : ℝ), (-t) ^ n / (1 + x) := by
      apply norm_integral_le_of_norm_le hx0
      · exact Eventually.of_forall fun t ht => by
          have hxt : x ≤ t := ht.1.le
          have hn : 0 ≤ -t := neg_nonneg.mpr ht.2
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hn _),
            abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
          exact div_le_div_of_nonneg_left (pow_nonneg hn _) (by linarith) (by linarith)
      · exact ((continuous_id.neg.pow n).div_const _).intervalIntegrable _ _
    _ = _ := by
      simp_rw [div_eq_mul_inv, integral_mul_const]
      rw [integral_comp_neg (fun t : ℝ => t ^ n)]
      simp only [neg_zero]
      rw [integral_pow]
      simp [abs_of_nonpos hx0, div_eq_mul_inv, mul_assoc, mul_comm]

private lemma tends_to_log {x : ℝ} (hx : -1 < x) (hx1 : x ≤ 1) :
    Tendsto (partialSum x) atTop (𝓝 (Real.log (1 + x))) := by
  have hab : |x| ≤ 1 := abs_le.mpr ⟨hx.le, hx1⟩
  let c : ℝ := if 0 ≤ x then 1 else (1 + x)⁻¹
  have hb (n : ℕ) : ‖Real.log (1 + x) - partialSum x n‖ ≤ c * (1 / (↑n + 1)) := by
    rw [Real.norm_eq_abs]
    have hp : |x| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hab
    by_cases h : 0 ≤ x
    · simp only [c, ite_eq_left h, one_mul]
      apply (error_nonneg h n).trans
      rw [abs_of_nonneg h] at hp
      exact div_le_div_of_nonneg_right hp (by positivity : 0 ≤ (n : ℝ) + 1)
    · simp only [c, ite_eq_right h]
      apply (error_neg hx (le_of_not_ge h) n).trans
      calc
        |x| ^ (n + 1) / ((↑n + 1) * (1 + x)) ≤ 1 / ((↑n + 1) * (1 + x)) :=
          div_le_div_of_nonneg_right hp (mul_nonneg (by positivity) (by linarith))
        _ = _ := by rw [div_eq_mul_inv, mul_inv, one_mul, one_div, mul_comm]
  have hc : Tendsto (fun n : ℕ => c * (1 / (↑n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
  have he := squeeze_zero_norm hb hc
  simpa using tendsto_const_nhds (x := Real.log (1 + x)) |>.sub he

private lemma negative_one_diverges : ¬ ∃ z, Tendsto (partialSum (-1)) atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have ht (n : ℕ) : -partialSum (-1) n = ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
    unfold partialSum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    simp only [term, pow_succ (-1 : ℝ), mul_neg, mul_one, ← pow_add, ← two_mul]
    simp [one_div]
    ring
  have hc : Tendsto (fun n : ℕ => ∑ k ∈ range n, 1 / ((k : ℝ) + 1)) atTop (𝓝 (-z)) := by
    simpa only [ht] using hz.neg
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop _ hc

private lemma outside_diverges {x : ℝ} (hx : 1 < |x|) :
    ¬ ∃ z, Tendsto (partialSum x) atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have hs : Tendsto (fun n : ℕ => partialSum x (n + 1)) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (term x) atTop (𝓝 0) := by
    have hd := hs.sub hz
    simpa [partialSum, sum_range_succ] using hd
  have hl (n : ℕ) : |x| - 1 ≤ ‖term x n‖ := by
    rw [term, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    have hb := one_add_mul_le_pow (a := |x| - 1) (by linarith) (n + 1)
    rw [show 1 + (|x| - 1) = |x| by ring, Nat.cast_succ] at hb
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hh : |x| - 1 ≤ 0 := ge_of_tendsto he.norm (Eventually.of_forall hl)
  linarith

/-- The convergence interval, error on [0,1], value at 1, and divergence elsewhere. -/
theorem logarithmSeries :
    (∀ x : ℝ, -1 < x → x ≤ 1 → Tendsto (partialSum x) atTop (𝓝 (Real.log (1 + x)))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ n : ℕ,
      |Real.log (1 + x) - partialSum x n| ≤ x ^ (n + 1) / (↑n + 1)) ∧
    Tendsto (partialSum 1) atTop (𝓝 (Real.log 2)) ∧
    ∀ x : ℝ, x ≤ -1 ∨ 1 < x → ¬ ∃ z, Tendsto (partialSum x) atTop (𝓝 z) := by
  refine ⟨fun _ => tends_to_log, fun _ h _ => error_nonneg h, ?_, ?_⟩
  · have h := tends_to_log (x := 1) (by norm_num) le_rfl
    norm_num at h
    exact h
  · rintro x (h | h)
    · rcases h.lt_or_eq with h' | rfl
      · exact outside_diverges (by rw [abs_of_neg (by linarith)]; linarith)
      · exact negative_one_diverges
    · exact outside_diverges (by rw [abs_of_pos (by linarith)]; exact h)

end Arche.Lessons.Astra.AnaSeriesOSmallGapsAnalysis1.Logarithm
