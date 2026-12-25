import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.series.blocks.over-the-edge`, stated in the section
"What one more book gives" and used for the powers of `q` in "Only the numbers 1, 2, 4, 8".
-/

open Filter Topology Finset

/-- The partial sum `a 1 + … + a n`. -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, a i

theorem S_succ (a : ℕ → ℝ) (n : ℕ) : S a (n + 1) = S a n + a (n + 1) :=
  sum_Icc_succ_top (by omega) a

/-- The claim `m2`. -/
theorem certificate :
    -- no term is negative: the partial sums never fall
    (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ a n) → Monotone (S a) ∧
      -- either they stay below some bound, and then they converge
      ((∃ B, ∀ n, S a n ≤ B) → ∃ s, Tendsto (S a) atTop (𝓝 s)) ∧
      -- or they tend to infinity
      ((¬ ∃ B, ∀ n, S a n ≤ B) → Tendsto (S a) atTop atTop) ∧
      -- and never both
      ¬ ((∃ B, ∀ n, S a n ≤ B) ∧ Tendsto (S a) atTop atTop)) ∧
    -- the partial sums of `1/2 + 1/4 + 1/8 + ⋯`
    (∀ n, S (fun n => 1 / (2 : ℝ) ^ n) n = 1 - 1 / 2 ^ n) ∧
    -- every term is half of what is missing to 1
    (∀ n, 1 / (2 : ℝ) ^ (n + 1) = 1 / 2 * (1 - S (fun n => 1 / (2 : ℝ) ^ n) n)) ∧
    -- so they never pass 1, and 1 is the value
    (∀ n, S (fun n => 1 / (2 : ℝ) ^ n) n < 1) ∧
    Tendsto (S fun n => 1 / (2 : ℝ) ^ n) atTop (𝓝 1) ∧
    -- `1 + q + ⋯ + q ^ n` for `0 ≤ q < 1`, and the value of the whole sum
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      (∀ n : ℕ, ∑ i ∈ range (n + 1), q ^ i = (1 - q ^ (n + 1)) / (1 - q)) ∧
      Tendsto (fun n : ℕ => ∑ i ∈ range (n + 1), q ^ i) atTop (𝓝 (1 / (1 - q)))) ∧
    -- for `q ≥ 1` the partial sums tend to infinity
    (∀ q : ℝ, 1 ≤ q → Tendsto (fun n : ℕ => ∑ i ∈ range (n + 1), q ^ i) atTop atTop) := by
  have half : ∀ n, S (fun n => 1 / (2 : ℝ) ^ n) n = 1 - 1 / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [S_succ, ih, pow_succ]
      field_simp
      ring
  refine ⟨?_, half, ?_, ?_, ?_, ?_, ?_⟩
  · intro a h
    have mono : Monotone (S a) := monotone_nat_of_le_succ fun n => by
      rw [S_succ]
      linarith [h (n + 1) (by omega)]
    refine ⟨mono, ?_, ?_, ?_⟩
    · rintro ⟨B, hB⟩
      exact ⟨_, tendsto_atTop_ciSup mono ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩⟩
    · intro hn
      refine tendsto_atTop_atTop_of_monotone mono fun B => ?_
      by_contra hc
      push Not at hc
      exact hn ⟨B, fun n => (hc n).le⟩
    · rintro ⟨⟨B, hB⟩, ht⟩
      obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop B).exists
      exact absurd (hB n) (not_le.2 hn)
  · intro n
    rw [half, pow_succ]
    field_simp
    ring
  · intro n
    rw [half]
    have : (0 : ℝ) < 1 / 2 ^ n := by positivity
    linarith
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_sub 1
    rw [sub_zero] at h
    exact h.congr fun n => by rw [half, one_div_pow]
  · intro q h0 h1
    refine ⟨fun n => ?_, ?_⟩
    · rw [eq_div_iff (by linarith), geom_sum_mul_neg]
    · rw [one_div]
      exact (tendsto_add_atTop_iff_nat 1).2 (hasSum_geometric_of_lt_one h0 h1).tendsto_sum_nat
  · intro q hq
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have := card_nsmul_le_sum (range (n + 1)) (fun i => q ^ i) 1 fun i _ => one_le_pow₀ hq
    rw [card_range, nsmul_eq_mul, mul_one] at this
    refine le_trans ?_ this
    exact_mod_cast Nat.le_succ n

end Arche.Developments.OverTheEdge.Claim2
