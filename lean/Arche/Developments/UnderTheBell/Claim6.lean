import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
-- this linter runs into the recursion limit on the numerals below
set_option linter.constructorNameAsVariable false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.UnderTheBell.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.integral.gaussian.under-the-bell`: the boxes and the curve
of the section "When adding is too much work".
-/

/-- `f(1) + ⋯ + f(n)` without the area under `f` from `1` to `n`. -/
noncomputable def d (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, f k - ∫ x in (1 : ℝ)..n, f x

theorem integrable {f : ℝ → ℝ} (anti : AntitoneOn f (Ici 1)) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable f volume a b :=
  (anti.mono fun x (hx : x ∈ uIcc a b) => (le_min ha hb).trans hx.1).intervalIntegrable

/-- The piece number `n` lies between the heights `f(n + 1)` and `f(n)`. -/
theorem piece {f : ℝ → ℝ} (anti : AntitoneOn f (Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    f (n + 1 : ℕ) ≤ ∫ x in (n : ℝ)..(n + 1 : ℕ), f x ∧
      ∫ x in (n : ℝ)..(n + 1 : ℕ), f x ≤ f n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ (n + 1 : ℕ) := by push_cast; linarith
  have i := integrable anti h1 (h1.trans h2)
  have w : ((n + 1 : ℕ) : ℝ) - n = 1 := by push_cast; ring
  constructor
  · have := intervalIntegral.integral_mono_on h2 (intervalIntegrable_const (c := f (n + 1 : ℕ))) i
      (fun x hx => anti (h1.trans hx.1) (h1.trans h2) hx.2)
    simpa [intervalIntegral.integral_const, w] using this
  · have := intervalIntegral.integral_mono_on h2 i (intervalIntegrable_const (c := f n))
      (fun x hx => anti h1 (h1.trans hx.1) hx.1)
    simpa [intervalIntegral.integral_const, w] using this

theorem d_succ {f : ℝ → ℝ} (anti : AntitoneOn f (Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    d f (n + 1) = d f n + f (n + 1 : ℕ) - ∫ x in (n : ℝ)..(n + 1 : ℕ), f x := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (n + 1 : ℕ) := by push_cast; linarith
  rw [d, d, Finset.sum_Icc_succ_top (by omega), ← intervalIntegral.integral_add_adjacent_intervals
    (integrable anti le_rfl h1) (integrable anti h1 h2)]
  ring

theorem d_one (f : ℝ → ℝ) : d f 1 = f 1 := by simp [d]

/-- The general statement: `d f n` falls and lies between `f(n)` and `f(1)`; so it has a limit. -/
theorem limit {f : ℝ → ℝ} (anti : AntitoneOn f (Ici 1)) (nonneg : ∀ x ∈ Ici (1 : ℝ), 0 ≤ f x) :
    (∀ n : ℕ, 1 ≤ n → d f (n + 1) ≤ d f n) ∧ (∀ n : ℕ, 1 ≤ n → f n ≤ d f n ∧ d f n ≤ f 1) ∧
      ∃ L, Tendsto (d f) atTop (𝓝 L) ∧ 0 ≤ L ∧ L ≤ f 1 := by
  have fall : ∀ n : ℕ, 1 ≤ n → d f (n + 1) ≤ d f n := by
    intro n hn
    rw [d_succ anti hn]
    linarith [(piece anti hn).1]
  have bd : ∀ n : ℕ, 1 ≤ n → f n ≤ d f n ∧ d f n ≤ f 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [d_one]
    | succ n hn ih =>
      refine ⟨?_, (fall n hn).trans ih.2⟩
      rw [d_succ anti hn]
      linarith [(piece anti hn).2]
  have b0 : ∀ n : ℕ, 0 ≤ d f (n + 1) := fun n =>
    (nonneg _ (by simp)).trans (bd (n + 1) (by omega)).1
  have an : Antitone fun n => d f (n + 1) := antitone_nat_of_succ_le fun n => fall (n + 1) (by omega)
  have t := tendsto_atTop_ciInf an ⟨0, by rintro _ ⟨n, rfl⟩; exact b0 n⟩
  exact ⟨fall, bd, _, (tendsto_add_atTop_iff_nat 1).1 t, ge_of_tendsto' t b0,
    le_of_tendsto' t fun n => (bd (n + 1) (by omega)).2⟩

/-- The sum of fractions, seen as a real number. -/
theorem sum_cast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) = ((∑ k ∈ Finset.Icc 1 n, 1 / (k : ℚ) : ℚ) : ℝ) := by
  push_cast
  rfl

/-- The sum of the first thousand terms, to seven decimals. -/
theorem sum_thousand : (7.4854708 : ℝ) < ∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℝ) ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℝ) < 7.4854709 := by
  have h : (7.4854708 : ℚ) < ∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℚ) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℚ) < 7.4854709 := by decide +kernel
  rw [sum_cast]
  generalize ∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℚ) = q at h
  constructor
  · have := (Rat.cast_lt (K := ℝ)).2 h.1
    norm_num at this ⊢
    exact this
  · have := (Rat.cast_lt (K := ℝ)).2 h.2
    norm_num at this ⊢
    exact this

/-- The logarithm of `1000`, from `1000 = 2 ^ 10 / 1.024`. -/
theorem log_thousand : (6.907755 : ℝ) < Real.log 1000 ∧ Real.log 1000 < 6.907756 := by
  have e : Real.log 1000 = 10 * Real.log 2 - Real.log ((1 + 3 / 253) / (1 - 3 / 253)) := by
    rw [show (10 : ℝ) = (10 : ℕ) by norm_num, ← Real.log_pow, ← Real.log_div (by norm_num)
      (by norm_num)]
    norm_num
  have l := Real.sum_range_le_log_div (x := 3 / 253) (by norm_num) (by norm_num) 2
  have u := Real.log_div_le_sum_range_add (x := 3 / 253) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at l u
  norm_num at e
  rw [e]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The claim `m6`. -/
theorem certificate :
    -- for every function that is not negative and never rises
    (∀ f : ℝ → ℝ, AntitoneOn f (Ici 1) → (∀ x ∈ Ici (1 : ℝ), 0 ≤ f x) →
      -- each piece lies between the heights `f(n + 1)` and `f(n)`, the difference never rises, and
      -- it lies between `f(n)` and `f(1)`
      (∀ n : ℕ, 1 ≤ n → f (n + 1 : ℕ) ≤ ∫ x in (n : ℝ)..(n + 1 : ℕ), f x ∧
        ∫ x in (n : ℝ)..(n + 1 : ℕ), f x ≤ f n) ∧
      (∀ n : ℕ, 1 ≤ n → d f (n + 1) ≤ d f n) ∧
      (∀ n : ℕ, 1 ≤ n → f n ≤ d f n ∧ d f n ≤ f 1) ∧
      -- it has a limit between `0` and `f(1)`
      ∃ L, Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k - ∫ x in (1 : ℝ)..n, f x) atTop (𝓝 L) ∧
        0 ≤ L ∧ L ≤ f 1) ∧
    -- for `1/x` the area is the logarithm, and the limit is Euler's constant
    (∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..n, 1 / x = Real.log n) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) - ∫ x in (1 : ℝ)..n, 1 / x) atTop
      (𝓝 Real.eulerMascheroniConstant) ∧
    -- the sum up to `1000`
    |∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℝ) - (Real.log 1000 + 0.5772)| < 0.001 ∧
    -- both numbers are `7.485` to three decimals
    |∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℝ) - 7.485| < 0.0005 ∧
    |Real.log 1000 + 0.5772 - 7.485| < 0.0005 := by
  have area : ∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..n, 1 / x = Real.log n := by
    intro n hn
    rw [integral_one_div_of_pos one_pos (by exact_mod_cast hn), div_one]
  have s := sum_thousand
  obtain ⟨l1, l2⟩ := log_thousand
  refine ⟨fun f anti nonneg => ⟨fun n hn => piece anti hn, limit anti nonneg⟩, area, ?_, ?_, ?_, ?_⟩
  · refine Real.tendsto_harmonic_sub_log.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [area n hn, harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  all_goals
    generalize ∑ k ∈ Finset.Icc (1 : ℕ) 1000, 1 / (k : ℝ) = q at s ⊢
    obtain ⟨s1, s2⟩ := s
    rw [abs_lt]
    constructor <;> linarith

end Arche.Developments.UnderTheBell.Claim6
