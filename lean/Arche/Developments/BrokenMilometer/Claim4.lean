import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim4

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m4` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the section "The milometer runs".

`integral f x y` is the integral of the lesson, with `integral f y x = -integral f x y`. At the ends
`a` and `b` continuity and slope are one-sided, from inside the interval.
-/

/-- The claim `m4`. -/
theorem certificate (f : ℝ → ℝ) (a b x : ℝ) (h : Integrable f a b) (hx : x ∈ Icc a b)
    (C : ContinuousWithinAt f (Icc a b) x) :
    -- the strip differs from the box `f(x) h` by at most `ε |h|`, for steps to both sides
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → x + s ∈ Icc a b →
      |integral f x (x + s) - f x * s| ≤ ε * |s|) ∧
    -- the strip is what the area up to the end gains
    (∀ s : ℝ, x + s ∈ Icc a b →
      integral f a (x + s) = integral f a x + integral f x (x + s)) ∧
    -- so the area up to `x` has the slope `f(x)` at `x`
    HasDerivWithinAt (fun y => integral f a y) (f x) (Icc a b) x := by
  have strip : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → x + s ∈ Icc a b →
      |integral f x (x + s) - f x * s| ≤ ε * |s| := by
    intro ε E
    obtain ⟨δ, D, H⟩ := Metric.continuousWithinAt_iff.1 C ε E
    refine ⟨δ, D, fun s hs hy => ?_⟩
    have P := Fundamental.bothWays h (c := f x) (M := ε) hx hy fun t ht T => by
      rw [add_sub_cancel_left] at T
      have := H ht (by rw [Real.dist_eq]; exact T.trans_lt hs)
      rw [Real.dist_eq] at this
      exact this.le
    rw [add_sub_cancel_left] at P
    rw [integral_between h hx hy]
    exact P
  refine ⟨strip, fun s hs => by rw [integral_between h hx hs]; ring, ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε E
  obtain ⟨δ, D, H⟩ := strip ε E
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x D)]
    with y hy hd
  have P := H (y - x) (by rwa [Metric.mem_ball, Real.dist_eq] at hd) (by simpa using hy)
  rw [add_sub_cancel, integral_between h hx hy] at P
  simpa [mul_comm] using P

end Arche.Developments.BrokenMilometer.Claim4
