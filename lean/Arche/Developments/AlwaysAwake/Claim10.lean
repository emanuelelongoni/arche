import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim10

/-!
Certificate for the counterexample to Cauchy's sentence in
`dev.logic.sentences.quantifiers.always-awake`, section "One for all": the series
`x + (x² - x) + (x³ - x²) + …` on the interval from 0 to 1, with both ends.
-/

open Filter Topology Set

/-- The terms of the series: `x`, `x² - x`, `x³ - x²`, … -/
def term : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => x ^ (k + 2) - x ^ (k + 1)

/-- The sum of the first `n` terms -/
def partialSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, term k x

/-- The first `n + 1` terms have the sum `x^(n + 1)`. -/
theorem partialSum_eq (n : ℕ) (x : ℝ) : partialSum (n + 1) x = x ^ (n + 1) := by
  induction n with
  | zero => simp [partialSum, term]
  | succ n ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ih, term]
    ring

/-- For `0 ≤ x < 1` the partial sums tend to 0. -/
theorem tendsto_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun n => partialSum n x) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [partialSum_eq]
  exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

/-- For `x = 1` they tend to 1. -/
theorem tendsto_one : Tendsto (fun n => partialSum n 1) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [partialSum_eq, one_pow]
  exact tendsto_const_nhds

/-- A function that is 0 for `0 ≤ x < 1` and 1 for `x = 1` is not continuous at 1. -/
theorem jump {f : ℝ → ℝ} (h0 : ∀ x ∈ Ico (0 : ℝ) 1, f x = 0) (h1 : f 1 = 1) :
    ¬ ContinuousWithinAt f (Icc 0 1) 1 := by
  intro h
  have hf : Tendsto f (𝓝[Ico 0 1] 1) (𝓝 1) := by
    have h' := (h.mono Ico_subset_Icc_self).tendsto
    rwa [h1] at h'
  have hg : Tendsto f (𝓝[Ico 0 1] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (h0 x hx).symm)
  have : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  exact one_ne_zero (tendsto_nhds_unique hf hg)

/-- The certificate. -/
theorem certificate :
    -- the terms are `x`, `x² - x`, `x³ - x²`, …
    ((∀ x, term 0 x = x) ∧ ∀ k x, term (k + 1) x = x ^ (k + 2) - x ^ (k + 1)) ∧
    -- the sum of the first `n + 1` of them is `x^(n + 1)`: the partial sums are `x`, `x²`, `x³`, …
    (∀ (n : ℕ) (x : ℝ), ∑ k ∈ Finset.range (n + 1), term k x = x ^ (n + 1)) ∧
    -- each term and each partial sum is continuous on `[0, 1]`
    (∀ k, ContinuousOn (term k) (Icc 0 1)) ∧
    (∀ n, ContinuousOn (fun x => ∑ k ∈ Finset.range n, term k x) (Icc 0 1)) ∧
    -- the partial sums converge at each point of `[0, 1]`
    (∃ f : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => ∑ k ∈ Finset.range n, term k x) atTop (𝓝 (f x))) ∧
    -- and the limit is 0 for `x < 1` and 1 for `x = 1`, and not continuous, namely not at 1
    ∀ f : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1,
        Tendsto (fun n => ∑ k ∈ Finset.range n, term k x) atTop (𝓝 (f x))) →
      (∀ x ∈ Ico (0 : ℝ) 1, f x = 0) ∧ f 1 = 1 ∧ ¬ ContinuousWithinAt f (Icc 0 1) 1 ∧
        ¬ ContinuousOn f (Icc 0 1) := by
  have hterm : ∀ k, Continuous (term k)
    | 0 => continuous_id
    | k + 1 => (continuous_pow (k + 2)).sub (continuous_pow (k + 1))
  have one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, partialSum_eq, fun k => (hterm k).continuousOn,
    fun n => (by fun_prop : Continuous fun x => ∑ k ∈ Finset.range n, term k x).continuousOn, ?_, fun f hf => ?_⟩
  · classical
    refine ⟨fun x => if x = 1 then 1 else 0, fun x hx => ?_⟩
    by_cases h : x = 1
    · subst h
      have e : (if (1 : ℝ) = 1 then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
      exact (congrArg 𝓝 e).symm ▸ tendsto_one
    · have e : (if x = 1 then (1 : ℝ) else 0) = 0 := ite_eq_right h
      exact (congrArg 𝓝 e).symm ▸ tendsto_zero hx.1 (lt_of_le_of_ne hx.2 h)
  · have h0 : ∀ x ∈ Ico (0 : ℝ) 1, f x = 0 := fun x hx =>
      tendsto_nhds_unique (hf x ⟨hx.1, hx.2.le⟩) (tendsto_zero hx.1 hx.2)
    have h1 : f 1 = 1 := tendsto_nhds_unique (hf 1 one_mem) tendsto_one
    exact ⟨h0, h1, jump h0 h1, fun h => jump h0 h1 (h 1 one_mem)⟩

end Arche.Developments.AlwaysAwake.Claim10
