import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim5

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m5` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the solution of the exercise "Both directions".

The slope at the ends `a` and `b` is one-sided, from inside the interval.
-/

/-- The claim `m5`. -/
theorem certificate (F f : ℝ → ℝ) (a b : ℝ) (e : a < b)
    (H : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    -- (1) a continuous slope: `F(x) - F(a)` is the area up to `x`
    (ContinuousOn f (Icc a b) → ∀ x ∈ Icc a b, F x - F a = integral f a x) ∧
    -- (2) a bounded slope: the change of `F` lies between the two sums, for every cutting
    (Bounded f a b → ∀ p : Defs.Partition a b, lower f p ≤ F b - F a ∧ F b - F a ≤ upper f p) ∧
    -- so, if the slope is integrable, the change of `F` is its integral
    (Integrable f a b → integral f a b = F b - F a) := by
  refine ⟨fun C x hx => ?_, fun B p => change_between B F H p, fun h =>
    h.unique (change_between h.1 F H)⟩
  -- both `F` and the area have the slope `f`, so they differ by a constant
  obtain ⟨A, D, -⟩ := Fundamental.antiderivative e C
  obtain ⟨c, hc⟩ := D F _ H A
  have L := hc a (left_mem_Icc.2 e.le)
  have R := hc x hx
  simp only [Fundamental.area, integral_self] at L R
  linarith

end Arche.Developments.BrokenMilometer.Claim5
