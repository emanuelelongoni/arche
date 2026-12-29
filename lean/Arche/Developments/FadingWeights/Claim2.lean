import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

open Filter Finset Topology
open scoped ENNReal

namespace Arche.Developments.FadingWeights.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.series.abel.fading-weights`: the circle of convergence, and
three series on it.
-/

/-- The infinite sum `a 1 + a 2 + a 3 + ⋯` has a value: its partial sums have a limit.
A constant term `a 0` in front would only move all partial sums by the same number. -/
def HasValue (a : ℕ → ℂ) : Prop := ∃ s, Tendsto (fun N => ∑ n ∈ Icc 1 N, a n) atTop (𝓝 s)

/-- The radius of convergence of the power series with the coefficients `c 0, c 1, c 2, …`: the least
upper bound in `[0, ∞]` of all `r ≥ 0` for which the numbers `|c n| r ^ n` are bounded. -/
noncomputable def radius (c : ℕ → ℂ) : ℝ≥0∞ :=
  sSup {t | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ ∃ M : ℝ, ∀ n : ℕ, ‖c n‖ * r ^ n ≤ M}

theorem sum_shift (a : ℕ → ℂ) (N : ℕ) : ∑ n ∈ Icc 1 N, a n = ∑ i ∈ range N, a (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem HasValue.tendsto_zero {a : ℕ → ℂ} (h : HasValue a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := h
  simp only [sum_shift] at hs
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa [sum_range_succ] using ((tendsto_add_atTop_iff_nat 1).2 hs).sub hs

/-- The comparison of the text. -/
theorem compare {c : ℕ → ℂ} {r M : ℝ} (hr : 0 < r) (h : ∀ n, ‖c n‖ * r ^ n ≤ M) {z : ℂ}
    (hz : ‖z‖ < r) :
    (∀ n, ‖c n * z ^ n‖ ≤ M * (‖z‖ / r) ^ n) ∧ Summable fun n => ‖c n * z ^ n‖ := by
  have b : ∀ n, ‖c n * z ^ n‖ ≤ M * (‖z‖ / r) ^ n := fun n => by
    calc ‖c n * z ^ n‖ = ‖c n‖ * r ^ n * (‖z‖ / r) ^ n := by
          rw [norm_mul, norm_pow, div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (h n) (by positivity)
  exact ⟨b, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b ((summable_geometric_of_lt_one
    (by positivity) ((div_lt_one hr).2 hz)).mul_left M)⟩

theorem inside {c : ℕ → ℂ} {z : ℂ} (hz : ENNReal.ofReal ‖z‖ < radius c) :
    Summable fun n => ‖c n * z ^ n‖ := by
  obtain ⟨_, ⟨r, -, rfl, M, hM⟩, h⟩ := lt_sSup_iff.1 hz
  have h : ‖z‖ < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).1 h
  exact (compare ((norm_nonneg z).trans_lt h) hM h).2

theorem outside {c : ℕ → ℂ} {z : ℂ} (hz : radius c < ENNReal.ofReal ‖z‖) :
    ¬ ∃ M, ∀ n, ‖c n * z ^ n‖ ≤ M := by
  rintro ⟨M, hM⟩
  exact hz.not_ge (le_sSup ⟨‖z‖, norm_nonneg z, rfl, M, fun n => by simpa using hM n⟩)

theorem HasValue.bounded {a : ℕ → ℂ} (h : HasValue a) : ∃ M, ∀ n, ‖a n‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.tendsto_zero.norm.bddAbove_range
  exact ⟨M, fun n => hM (Set.mem_range_self n)⟩

/-- If the sizes of all coefficients are at most `1`, and at least `1/n²` for `n ≥ 1`, the radius is `1`. -/
theorem radius_one {c : ℕ → ℂ} (h1 : ∀ n, ‖c n‖ ≤ 1) (h2 : ∀ n : ℕ, 1 ≤ n → 1 / (n : ℝ) ^ 2 ≤ ‖c n‖) :
    radius c = 1 := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, M, hM⟩
    by_contra! h
    have r1 : 1 < r := by rwa [ENNReal.one_lt_ofReal] at h
    have t := (tendsto_pow_const_div_const_pow_of_one_lt 2 r1).const_mul M
    rw [mul_zero] at t
    obtain ⟨n, hn, h0⟩ := ((t.eventually (gt_mem_nhds zero_lt_one)).and
      (eventually_ge_atTop 1)).exists
    have pn : (0 : ℝ) < n := by exact_mod_cast h0
    have pr : 0 < r ^ n := by positivity
    have := (mul_le_mul_of_nonneg_right (h2 n h0) pr.le).trans (hM n)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
    rw [← mul_div_assoc, div_lt_one pr] at hn
    linarith
  · exact le_sSup ⟨1, zero_le_one, by simp, 1, fun n => by simpa using h1 n⟩

/-- The sums `z + z² + ⋯ + z^n` stay bounded on the circle, except at `z = 1`. -/
theorem rhythm {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, z ^ k = (z - z ^ (n + 1)) / (1 - z) ∧
      ‖∑ k ∈ Icc 1 n, z ^ k‖ ≤ 2 / ‖1 - z‖ := by
  have ne : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  have e : ∑ k ∈ Icc 1 n, z ^ k = (z - z ^ (n + 1)) / (1 - z) := by
    rw [eq_div_iff ne]
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), add_mul, ih]; ring
  refine ⟨e, ?_⟩
  rw [e, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc _ ≤ ‖z‖ + ‖z ^ (n + 1)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow]; norm_num

/-- The claim `m2`. -/
theorem certificate :
    -- bounded at one distance `r`, absolutely convergent everywhere further in
    (∀ (c : ℕ → ℂ) (r M : ℝ), 0 < r → (∀ n, ‖c n‖ * r ^ n ≤ M) → ∀ z : ℂ, ‖z‖ < r →
      (∀ n, ‖c n * z ^ n‖ ≤ M * (‖z‖ / r) ^ n) ∧ Summable fun n => ‖c n * z ^ n‖) ∧
    -- inside the circle: absolute convergence
    (∀ (c : ℕ → ℂ) (z : ℂ), ENNReal.ofReal ‖z‖ < radius c → Summable fun n => ‖c n * z ^ n‖) ∧
    -- outside: the terms are not bounded, and there is no value
    (∀ (c : ℕ → ℂ) (z : ℂ), radius c < ENNReal.ofReal ‖z‖ →
      (¬ ∃ M, ∀ n, ‖c n * z ^ n‖ ≤ M) ∧ ¬ HasValue fun n => c n * z ^ n) ∧
    -- the three series have the radius 1
    (radius (fun n => if n = 0 then 0 else 1) = 1 ∧ radius (fun n => 1 / n) = 1 ∧
      radius (fun n => 1 / n ^ 2) = 1) ∧
    -- and on the circle
    (∀ z : ℂ, ‖z‖ = 1 → (¬ HasValue fun n => z ^ n) ∧ ((HasValue fun n => z ^ n / n) ↔ z ≠ 1) ∧
      Summable fun n : ℕ => ‖z ^ n / n ^ 2‖) ∧
    -- the bound in the footnote
    (∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ∀ n : ℕ,
      ∑ k ∈ Icc 1 n, z ^ k = (z - z ^ (n + 1)) / (1 - z) ∧
      ‖∑ k ∈ Icc 1 n, z ^ k‖ ≤ 2 / ‖1 - z‖) := by
  refine ⟨fun c r M hr h z hz => compare hr h hz, fun c z => inside,
    fun c z h => ⟨outside h, fun v => outside h v.bounded⟩, ⟨?_, ?_, ?_⟩, fun z hz => ⟨?_, ?_, ?_⟩,
    fun z hz h1 n => rhythm hz h1 n⟩
  · refine radius_one (fun n => ?_) fun n hn => ?_
    · split_ifs <;> simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [ite_eq_right (by omega), norm_one, div_le_one (by positivity)]
      nlinarith
  · refine radius_one (fun n => ?_) fun n hn => ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (by positivity)]
        exact this
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [norm_div, norm_one, Complex.norm_natCast]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · refine radius_one (fun n => ?_) fun n hn => ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, div_le_one (by positivity)]
        nlinarith
    · rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  · intro v
    have := v.tendsto_zero.norm
    simp only [norm_pow, hz, one_pow, norm_zero] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  · constructor
    · rintro ⟨s, hs⟩ rfl
      have hs := (Complex.continuous_re.tendsto s).comp hs
      have e : ∀ N : ℕ, (∑ n ∈ Icc 1 N, (1 : ℂ) ^ n / (n : ℂ)).re = ∑ i ∈ range N, 1 / ((i : ℝ) + 1) := by
        intro N
        rw [sum_shift, Complex.re_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [one_pow, show (1 : ℂ) / ((i + 1 : ℕ) : ℂ) = ((1 / ((i : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      simp only [Function.comp_def, e] at hs
      exact not_tendsto_nhds_of_tendsto_atTop
        Real.tendsto_sum_range_one_div_nat_succ_atTop _ hs
    · intro h1
      have anti : Antitone fun i : ℕ => 1 / ((i : ℝ) + 1) := fun i j h => by
        have : (i : ℝ) ≤ j := by exact_mod_cast h
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete
        (anti.cauchySeq_series_mul_of_tendsto_zero_of_bounded (z := fun i => z ^ (i + 1))
          (b := 2 / ‖1 - z‖) tendsto_one_div_add_atTop_nhds_zero_nat
          fun n => by rw [← sum_shift fun n => z ^ n]; exact (rhythm hz h1 n).2)
      refine ⟨s, hs.congr fun N => ?_⟩
      rw [sum_shift]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.real_smul]
      push_cast
      ring
  · refine (Real.summable_one_div_nat_pow.2 one_lt_two).congr fun n => ?_
    rw [norm_div, norm_pow, norm_pow, hz, one_pow, Complex.norm_natCast]

end Arche.Developments.FadingWeights.Claim2
