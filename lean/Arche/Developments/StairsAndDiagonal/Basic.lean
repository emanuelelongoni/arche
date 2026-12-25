import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The length of a graph over `[0, 1]`

Definitions and lemmas shared by the certificates of the claims `m7` and `m8` of
`dev.ana.exchange.derivative.stairs-and-diagonal`. Slopes are taken within `[0, 1]`, so they are
one-sided at the two end points.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Arche.Developments.StairsAndDiagonal

/-- The slope of `f` at `x`, for `f` as a function on `[0, 1]`. -/
noncomputable def slope (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Icc 0 1) x

/-- `f` has a slope at every point of `[0, 1]`, and the slope is continuous there. -/
def HasContinuousSlope (f : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ f (Icc 0 1) ∧ ContinuousOn (slope f) (Icc 0 1)

/-- The length of the graph of `f` from `0` to `1`, by the formula of the text. -/
noncomputable def L (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, √(1 + slope f x ^ 2)

/-- A formula for the slope on `[0, 1]` gives `slope`. -/
theorem slope_eq {f f' : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, slope f x = f' x :=
  fun x hx => (h x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

theorem hasContinuousSlope_of {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (c : ContinuousOn f' (Icc 0 1)) : HasContinuousSlope f :=
  ⟨fun x hx => (h x hx).differentiableWithinAt, c.congr (slope_eq h)⟩

variable {f : ℝ → ℝ}

theorem HasContinuousSlope.speed (hf : HasContinuousSlope f) :
    ContinuousOn (fun x => √(1 + slope f x ^ 2)) (Icc 0 1) :=
  (continuousOn_const.add (hf.2.pow 2)).sqrt

/-- Inside `[0, 1]` the slope is the ordinary derivative. -/
theorem HasContinuousSlope.hasDerivAt (hf : HasContinuousSlope f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (slope f x) x :=
  (hf.1 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- A function continuous on `[0, 1]` is integrable over every part of `[0, 1]`. -/
theorem integrable {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) : IntervalIntegrable w volume u v :=
  (hw.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable

end Arche.Developments.StairsAndDiagonal
