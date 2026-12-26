import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false

namespace Arche.Developments.AroundTheLamp.Claim6

open MeasureTheory

/-!
Certificate for the claim `m6` of `dev.top.sheaves.exact.around-the-lamp`, stated in the problem
"A slope around a lake". The places of the road are the real numbers, where `x` and `x + 3` are the
same place.
-/

/-- The height `g_k(x) = ∫_k^x f`. -/
noncomputable def height (f : ℝ → ℝ) (k x : ℝ) : ℝ := ∫ t in k..x, f t

/-- The interval of the `k`-th part of the road. -/
noncomputable def part (k : ℝ) : Set ℝ := Set.Ioo (k - 1 / 4) (k + 5 / 4)

variable {f : ℝ → ℝ}

theorem hasDerivAt_height (hf : Continuous f) (k x : ℝ) : HasDerivAt (height f k) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- Two heights on the line differ by an integral that does not depend on the place. -/
theorem height_sub (hf : Continuous f) (j k x : ℝ) :
    height f k x - height f j x = -∫ t in j..k, f t := by
  have := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) j k)
    (hf.intervalIntegrable k x)
  simp only [height]
  linarith

/-- One round further the height from `3` is the height from `0`. -/
theorem height_round (hp : ∀ x, f (x + 3) = f x) (x : ℝ) : height f 3 (x + 3) = height f 0 x := by
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := x) f 3
  simp only [hp, zero_add] at this
  exact this.symm

theorem difference_round (hf : Continuous f) (hp : ∀ x, f (x + 3) = f x) (x : ℝ) :
    height f 2 (x + 3) - height f 0 x = ∫ t in (2 : ℝ)..3, f t := by
  rw [← height_round hp]
  linarith [height_sub hf 2 3 (x + 3)]

theorem sum_integrals (hf : Continuous f) : -(∫ t in (0 : ℝ)..1, f t) + -(∫ t in (1 : ℝ)..2, f t) -
    (∫ t in (2 : ℝ)..3, f t) = -∫ t in (0 : ℝ)..3, f t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 1) (hf.intervalIntegrable 1 2)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 2) (hf.intervalIntegrable 2 3)
  linarith

/-- The claim `m6`. -/
theorem certificate (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ x, f (x + 3) = f x) :
    -- a height for the whole road exists exactly if the integral over one round is 0
    ((∃ g : ℝ → ℝ, (∀ x, HasDerivAt g (f x) x) ∧ ∀ x, g (x + 3) = g x) ↔
      ∫ t in (0 : ℝ)..3, f t = 0) ∧
    -- each `g_k` has the slope `f` on its part
    (∀ k x, x ∈ part k → HasDerivAt (height f k) (f x) x) ∧
    -- the differences around the places 1 and 2
    (∀ x ∈ part 0 ∩ part 1, height f 1 x - height f 0 x = -∫ t in (0 : ℝ)..1, f t) ∧
    (∀ x ∈ part 1 ∩ part 2, height f 2 x - height f 1 x = -∫ t in (1 : ℝ)..2, f t) ∧
    -- the difference around the place 0, which is also 3
    (∀ x, x ∈ part 0 → x + 3 ∈ part 2 →
      height f 2 (x + 3) - height f 0 x = ∫ t in (2 : ℝ)..3, f t) ∧
    -- `c₀₁ + c₁₂ - c₀₂`, for any numbers that are the differences on the three overlaps
    ∀ c₀₁ c₁₂ c₀₂ : ℝ, (∀ x ∈ part 0 ∩ part 1, height f 1 x - height f 0 x = c₀₁) →
      (∀ x ∈ part 1 ∩ part 2, height f 2 x - height f 1 x = c₁₂) →
      (∀ x, x ∈ part 0 → x + 3 ∈ part 2 → height f 2 (x + 3) - height f 0 x = c₀₂) →
      c₀₁ + c₁₂ - c₀₂ = -∫ t in (0 : ℝ)..3, f t := by
  refine ⟨⟨?_, fun h => ⟨height f 0, hasDerivAt_height hf 0, fun x => ?_⟩⟩,
    fun k x _ => hasDerivAt_height hf k x, fun x _ => height_sub hf 0 1 x,
    fun x _ => height_sub hf 1 2 x, fun x _ _ => difference_round hf hp x, ?_⟩
  · rintro ⟨g, hg, hper⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
      (hf.intervalIntegrable _ _), sub_eq_zero]
    simpa using hper 0
  · have h1 := height_sub hf 0 3 (x + 3)
    rw [h, height_round hp] at h1
    linarith
  · intro a b c ha hb hc
    have ha' := ha 1 ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
    have hb' := hb 2 ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
    have hc' := hc 0 (by constructor <;> norm_num) (by constructor <;> norm_num)
    rw [height_sub hf] at ha' hb'
    rw [difference_round hf hp] at hc'
    rw [← ha', ← hb', ← hc']
    exact sum_integrals hf

end Arche.Developments.AroundTheLamp.Claim6
