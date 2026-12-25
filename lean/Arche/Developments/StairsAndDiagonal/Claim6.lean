import Arche.Lessons.First.W5Exchange.Parameter

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.StairsAndDiagonal.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.exchange.derivative.stairs-and-diagonal`. `J` is an
interval with more than one point, open or not, bounded or not, and the slope in `t` is taken within
`J`. The argument is that of the text and of the atom `ana.exchange.parameter`, whose certified
lemmas are used. Mathlib's theorems on the derivative of a parametric integral are not used.
-/

open Arche.Lessons.First.W5Exchange

/-- The claim `m6`. `f' t x` is the slope of `f` in `t` at the point `(t, x)`. -/
theorem certificate {J : Set ℝ} (hJ : J.OrdConnected) (hn : J.Nontrivial) {a b : ℝ}
    (hab : a < b) {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (J ×ˢ Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ t ∈ J, HasDerivWithinAt (fun s => f s x) (f' t x) J t)
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (J ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ J) :
    -- the quotient is a value of the slope at some `t'` not farther from `t` than `|h|`
    (∀ x ∈ Icc a b, ∀ h, h ≠ 0 → t + h ∈ J →
      ∃ t' ∈ J, |t' - t| < |h| ∧ (f (t + h) x - f t x) / h = f' t' x) ∧
    -- one `δ` serves for all `x`
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ h, h ≠ 0 → |h| < δ → t + h ∈ J →
      |(f (t + h) x - f t x) / h - f' t x| ≤ ε) ∧
    -- so the slope of the integral is the integral of the slope
    HasDerivWithinAt (fun s => ∫ x in a..b, f s x) (∫ x in a..b, f' t x) J t :=
  ⟨fun x hx _ h0 hth => Parameter.quotient_eq_value hJ (hd x hx) ht h0 hth,
    fun _ hε => Parameter.quotients_close hJ hn hd hf' ht hε,
    Parameter.exchange_parameter hJ hn hab hf hd hf' t ht⟩

end Arche.Developments.StairsAndDiagonal.Claim6
