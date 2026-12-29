import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FadingWeights.Claim4

open Filter Finset Topology

/-!
Certificate for the claim `m4` of `dev.ana.series.abel.fading-weights`, stated in the exercise
"A wilder sum".
-/

/-- The terms of `1 - 2 + 3 - 4 + ...`; `term 0 = 1`. -/
def term (n : ℕ) : ℝ := (-1) ^ n * (n + 1)

/-- The sum of the first `n` terms. -/
def partialSum (n : ℕ) : ℝ := ∑ i ∈ range n, term i

/-- The average `(u 1 + ... + u n) / n` of the first `n` members of a sequence `u 1, u 2, ...`. -/
noncomputable def average (u : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, u (i + 1)) / n

lemma sums (m : ℕ) : partialSum (2 * m) = -m ∧ partialSum (2 * m + 1) = m + 1 := by
  induction m with
  | zero => simp [partialSum, term]
  | succ m ih =>
    have e : partialSum (2 * (m + 1)) = -(m + 1 : ℕ) := by
      have h : partialSum (2 * (m + 1)) = partialSum (2 * m + 1) + term (2 * m + 1) :=
        sum_range_succ _ _
      rw [h, ih.2, term, pow_succ, pow_mul]
      push_cast
      norm_num
      ring
    refine ⟨e, ?_⟩
    have h : partialSum (2 * (m + 1) + 1) = partialSum (2 * (m + 1)) + term (2 * (m + 1)) :=
      sum_range_succ _ _
    rw [h, e, term, pow_mul]
    push_cast
    norm_num
    ring

lemma sumOfSums (m : ℕ) : ∑ i ∈ range (2 * m), partialSum (i + 1) = 0 ∧
    ∑ i ∈ range (2 * m + 1), partialSum (i + 1) = m + 1 := by
  have odd (m : ℕ) (h : ∑ i ∈ range (2 * m), partialSum (i + 1) = 0) :
      ∑ i ∈ range (2 * m + 1), partialSum (i + 1) = m + 1 := by
    rw [sum_range_succ, h, (sums m).2, zero_add]
  have even : ∑ i ∈ range (2 * m), partialSum (i + 1) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, odd m ih,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, (sums (m + 1)).1]
      push_cast
      ring
  exact ⟨even, odd m even⟩

/-- One formula for all averages. That of the first `N = n + 1` partial sums is half of `1 + 1/N` for odd
`N`, and `0` for even `N`. -/
lemma formula (n : ℕ) : average partialSum (n + 1) =
    1 / 4 + (-1) ^ n / 4 + (1 + (-1) ^ n) / 4 * (1 / ((n : ℝ) + 1)) := by
  have pos : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [average, (sumOfSums m).2, pow_mul]
    push_cast at pos ⊢
    norm_num
    field_simp
    ring
  · rw [average, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, (sumOfSums (m + 1)).1, pow_succ,
      pow_mul]
    norm_num

lemma signs (n : ℕ) : |∑ i ∈ range n, (-1 : ℝ) ^ i| ≤ 1 := by
  have h : ∑ i ∈ range n, (-1 : ℝ) ^ i = (1 - (-1) ^ n) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] <;> norm_num

/-- The averages of the averages. -/
lemma second : Tendsto (average (average partialSum)) atTop (𝓝 (1 / 4)) := by
  have small : Tendsto (fun n : ℕ => (1 + (-1 : ℝ) ^ n) / 4 * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have p : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p]
    refine mul_le_of_le_one_left p.le ?_
    rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] <;> norm_num
  have mean := small.cesaro
  have osc : Tendsto (fun n : ℕ => (∑ i ∈ range n, (-1 : ℝ) ^ i) / n / 4) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_div, norm_div, Real.norm_eq_abs, Real.norm_natCast]
    have a : |∑ i ∈ range n, (-1 : ℝ) ^ i| / n ≤ 1 / n :=
      div_le_div_of_nonneg_right (signs n) (by positivity)
    have b : 0 ≤ |∑ i ∈ range n, (-1 : ℝ) ^ i| / n := by positivity
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  have all := (osc.add mean).const_add (1 / 4)
  rw [add_zero, add_zero] at all
  refine all.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (n : ℝ) ≠ 0 := by positivity
  conv_rhs => rw [average]
  simp only [formula, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  field_simp
  ring

/-- The claim `m4`. -/
theorem certificate :
    -- the partial sums are 1, -1, 2, -2, ...
    (∀ m : ℕ, 1 ≤ m → partialSum (2 * m - 1) = m ∧ partialSum (2 * m) = -m) ∧
    -- the averages of the first `2m` and of the first `2m - 1` partial sums
    (∀ m : ℕ, 1 ≤ m → average partialSum (2 * m) = 0 ∧
      average partialSum (2 * m - 1) = m / (2 * m - 1)) ∧
    -- the averages have no limit
    (¬ ∃ l, Tendsto (average partialSum) atTop (𝓝 l)) ∧
    -- the averages of the averages go to 1/4
    Tendsto (average (average partialSum)) atTop (𝓝 (1 / 4)) ∧
    -- the power series
    (∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n => term n * x ^ n) (1 / (1 + x) ^ 2)) ∧
    Tendsto (fun x : ℝ => ∑' n, term n * x ^ n) (𝓝[<] 1) (𝓝 (1 / 4)) := by
  have even (m : ℕ) : average partialSum (2 * m) = 0 := by
    rw [average, (sumOfSums m).1, zero_div]
  have odd (m : ℕ) : average partialSum (2 * m + 1) = (m + 1) / (2 * m + 1) := by
    rw [average, (sumOfSums m).2]
    push_cast
    rfl
  have series (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
      HasSum (fun n => term n * x ^ n) (1 / (1 + x) ^ 2) := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := -x)
      (by rwa [norm_neg, Real.norm_eq_abs, abs_of_nonneg h0])
    rw [sub_neg_eq_add] at h
    refine h.congr_fun ?_
    intro n
    simp only [term, Nat.choose_one_right, neg_pow x n]
    push_cast
    ring
  refine ⟨fun m hm => ?_, fun m hm => ⟨even m, ?_⟩, ?_, second, series, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨?_, (sums _).1⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, (sums k).2]
    push_cast
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, odd]
    push_cast
    ring
  · rintro ⟨l, h⟩
    have t : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
    have t' : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
    have z : l = 0 := tendsto_nhds_unique (h.comp t)
      (tendsto_const_nhds.congr (fun m => (even m).symm))
    have p : 1 / 2 ≤ l := ge_of_tendsto' (h.comp t') (fun m => by
      rw [Function.comp_apply, odd, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith)
    rw [z] at p
    norm_num at p
  · have c : Tendsto (fun x : ℝ => 1 / (1 + x) ^ 2) (𝓝[<] 1) (𝓝 (1 / 4)) := by
      have h : ContinuousAt (fun x : ℝ => 1 / (1 + x) ^ 2) 1 := by
        fun_prop (disch := norm_num)
      have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      norm_num at h' ⊢
      exact h'
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with x h1 h0
    exact (series x (le_of_lt h0) h1).tsum_eq.symm

end Arche.Developments.FadingWeights.Claim4
