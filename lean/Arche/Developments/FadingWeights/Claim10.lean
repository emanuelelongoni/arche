import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Filter Finset Topology

namespace Arche.Developments.FadingWeights.Claim10

/-!
Certificate for the last remark of the section "A power series is an average" of
`dev.ana.series.abel.fading-weights`: other fading weights need not agree on the lamp. Whoever counts
only the steps at which the lamp is on finds `1`.
-/

/-- The partial sums `1, 0, 1, 0, …` of `1 - 1 + 1 - ⋯`. -/
def lamp (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k

/-- Equal weights on the places `0, 2, …, 2n`, and nothing on the others. -/
noncomputable def w (n k : ℕ) : ℝ := if Even k ∧ k ≤ 2 * n then 1 / ((n : ℝ) + 1) else 0

theorem lamp_eq (n : ℕ) : lamp n = if Even n then 1 else 0 := by
  induction n with
  | zero => simp [lamp]
  | succ n ih =>
    rw [lamp, sum_range_succ, ← lamp, ih, pow_succ]
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h, h.neg_one_pow, ite_eq_right (by simpa [Nat.even_add_one] using h)]
      norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), h.neg_one_pow,
        ite_eq_left (by simpa [Nat.even_add_one] using h)]
      norm_num

/-- The weights add up to 1. -/
theorem w_sum (n : ℕ) : HasSum (w n) 1 := by
  have off : ∀ k, k ∉ (range (n + 1)).image (fun i => 2 * i) → w n k = 0 := by
    intro k hk
    refine ite_eq_right fun ⟨⟨i, hi⟩, h⟩ => hk (mem_image.2 ⟨i, mem_range.2 (by omega), by omega⟩)
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) off
  rw [sum_image (fun a _ b _ h => by simpa using h)] at h
  have e : ∑ i ∈ range (n + 1), w n (2 * i) = 1 := by
    have c : ∀ i ∈ range (n + 1), w n (2 * i) = 1 / ((n : ℝ) + 1) := fun i hi =>
      ite_eq_left ⟨even_two_mul i, by have := mem_range.1 hi; omega⟩
    rw [sum_congr rfl c, sum_const, card_range, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (by positivity)
  rwa [e] at h

/-- Fading weights that find `1` for the lamp. -/
theorem certificate :
    -- the partial sums of `1 - 1 + 1 - ⋯`: the lamp is on at the places `0, 2, 4, …`
    (∀ n, lamp n = if Even n then 1 else 0) ∧
    -- the weights are not negative, add up to 1, and each place loses its weight
    (∀ n k, 0 ≤ w n k) ∧ (∀ n, HasSum (w n) 1) ∧
    (∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)) ∧
    -- every average is 1, so they go to 1 and not to `1/2`
    (∀ n, HasSum (fun k => w n k * lamp k) 1) ∧
    Tendsto (fun n => ∑' k, w n k * lamp k) atTop (𝓝 1) := by
  have av : ∀ n, HasSum (fun k => w n k * lamp k) 1 := fun n =>
    (w_sum n).congr_fun fun k => by
      rw [lamp_eq, w]
      split_ifs with h1 h2 h2 <;> simp_all
  have nn : ∀ n k, 0 ≤ w n k := fun n k => by unfold w; split_ifs <;> positivity
  refine ⟨lamp_eq, nn, w_sum, fun k => ?_, av, ?_⟩
  · refine squeeze_zero (fun n => nn n k) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    unfold w
    split_ifs
    · exact le_rfl
    · positivity
  · exact tendsto_const_nhds.congr fun n => (av n).tsum_eq.symm

end Arche.Developments.FadingWeights.Claim10
