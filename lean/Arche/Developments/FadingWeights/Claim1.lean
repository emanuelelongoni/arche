import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

open Filter Finset Topology

namespace Arche.Developments.FadingWeights.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.series.abel.fading-weights`: the sum `1 - 1 + 1 - ⋯`.

The terms are `(-1)^n` for `n = 0, 1, 2, …`. An infinite sum has the value `s` if its partial sums
tend to `s`.
-/

/-- The partial sum `1 - 1 + 1 - ⋯` with `n + 1` terms. For `n = 0, 1, 2, …` these are the partial sums
in their order. -/
def lamp (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k

/-- The average of the first `n` partial sums. -/
noncomputable def average (n : ℕ) : ℝ := (∑ i ∈ range n, lamp i) / n

theorem lamp_two (m : ℕ) : lamp (2 * m) = 1 ∧ lamp (2 * m + 1) = 0 := by
  have e : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m) = 1 := fun m => by rw [pow_mul]; norm_num
  have o : ∀ m : ℕ, lamp (2 * m + 1) = lamp (2 * m) - 1 := fun m => by
    rw [lamp, sum_range_succ, pow_succ, e, lamp]; ring
  have h : lamp (2 * m) = 1 := by
    induction m with
    | zero => simp [lamp]
    | succ m ih =>
      rw [lamp, sum_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ← lamp, o, ih,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, e]
      norm_num
  exact ⟨h, by rw [o, h]; norm_num⟩

theorem sum_lamp (m : ℕ) :
    ∑ i ∈ range (2 * m), lamp i = m ∧ ∑ i ∈ range (2 * m + 1), lamp i = m + 1 := by
  have h : ∑ i ∈ range (2 * m), lamp i = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        (lamp_two m).1, (lamp_two m).2]
      push_cast; ring
  exact ⟨h, by rw [sum_range_succ, h, (lamp_two m).1]⟩

theorem average_even {n : ℕ} (hn : 0 < n) (h : Even n) : average n = 1 / 2 := by
  obtain ⟨m, rfl⟩ := h
  have : (m : ℝ) ≠ 0 := by norm_cast; omega
  rw [average, ← two_mul, (sum_lamp m).1]
  push_cast
  field_simp

theorem average_odd {n : ℕ} (h : Odd n) : average n = (n + 1) / (2 * n) := by
  obtain ⟨m, rfl⟩ := h
  have : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  rw [average, (sum_lamp m).2]
  push_cast
  field_simp
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the partial sums are 1, 0, 1, 0, …
    (∀ m, lamp (2 * m) = 1 ∧ lamp (2 * m + 1) = 0) ∧
    -- the sum has no value
    (¬ ∃ s, Tendsto lamp atTop (𝓝 s)) ∧
    -- `1 - x + x² - ⋯ = 1/(1 + x)` for `0 ≤ x < 1`, and the sum converges absolutely
    (∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n : ℕ => (-1) ^ n * x ^ n) (1 / (1 + x))) ∧
    -- which tends to 1/2 if `x` goes to 1
    Tendsto (fun x : ℝ => ∑' n : ℕ, (-1) ^ n * x ^ n) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
    -- the averages of the first `n` partial sums
    (∀ n, 0 < n → Even n → average n = 1 / 2) ∧
    (∀ n, Odd n → average n = (n + 1) / (2 * n)) ∧
    Tendsto average atTop (𝓝 (1 / 2)) := by
  have geo : ∀ x : ℝ, 0 ≤ x → x < 1 →
      HasSum (fun n : ℕ => (-1) ^ n * x ^ n) (1 / (1 + x)) := by
    intro x h0 h1
    have := hasSum_geometric_of_abs_lt_one (r := -x) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
    simpa [neg_pow x, one_div] using this
  refine ⟨lamp_two, ?_, geo, ?_, fun n => average_even, fun n => average_odd, ?_⟩
  · rintro ⟨s, hs⟩
    have t : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
    have t' : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
    have a := hs.comp t
    have b := hs.comp t'
    simp only [Function.comp_def, (lamp_two _).1, (lamp_two _).2] at a b
    have := (tendsto_nhds_unique a tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique b tendsto_const_nhds)
    norm_num at this
  · have c : Tendsto (fun x : ℝ => 1 / (1 + x)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
      have : ContinuousAt (fun x : ℝ => 1 / (1 + x)) 1 := by fun_prop (disch := norm_num)
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      norm_num at h ⊢
      exact h
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with x h1 h0
    exact (geo x (le_of_lt h0) h1).tsum_eq.symm
  · have z : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [eventually_gt_atTop 0] with n hn
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    rcases Nat.even_or_odd n with h | h
    · rw [average_even hn h, sub_self, norm_zero]; positivity
    · rw [average_odd h, show ((n : ℝ) + 1) / (2 * n) - 1 / 2 = 1 / 2 * (1 / n) by field_simp; ring,
        Real.norm_of_nonneg (by positivity)]
      linarith [show 0 < 1 / (n : ℝ) by positivity]

end Arche.Developments.FadingWeights.Claim1
