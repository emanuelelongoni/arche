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

/-- The mean value theorem on `J`: the quotient is the slope at a point strictly between `t` and
`t + h`. -/
theorem quotient_between {J : Set ℝ} (hJ : J.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ s ∈ J, HasDerivWithinAt φ (φ' s) J s) {t h : ℝ} (ht : t ∈ J) (h0 : h ≠ 0)
    (hth : t + h ∈ J) :
    ∃ s ∈ J, s ∈ uIoo t (t + h) ∧ |s - t| < |h| ∧ (φ (t + h) - φ t) / h = φ' s := by
  have key (p q : ℝ) (hp : p ∈ J) (hq : q ∈ J) (hpq : p < q) :
      ∃ s ∈ Ioo p q, φ' s = (φ q - φ p) / (q - p) :=
    exists_hasDerivAt_eq_slope φ φ' hpq
      (fun s hs => ((hd s (hJ.out hp hq hs)).continuousWithinAt).mono (hJ.out hp hq))
      fun s hs => (hd s (hJ.out hp hq (Ioo_subset_Icc_self hs))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hs.1 hs.2) (hJ.out hp hq))
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · obtain ⟨s, hs, e⟩ := key (t + h) t hth ht (by linarith)
    refine ⟨s, hJ.out hth ht (Ioo_subset_Icc_self hs), ?_, ?_, ?_⟩
    · rwa [uIoo_of_ge (by linarith)]
    · rw [abs_of_neg hneg, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · rw [e, show t - (t + h) = -h by ring, div_neg, ← neg_div, neg_sub]
  · obtain ⟨s, hs, e⟩ := key t (t + h) ht hth (by linarith)
    refine ⟨s, hJ.out ht hth (Ioo_subset_Icc_self hs), ?_, ?_, ?_⟩
    · rwa [uIoo_of_le (by linarith)]
    · rw [abs_of_pos hpos, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · rw [e, add_sub_cancel_left]

/-- The claim `m6`. `f' t x` is the slope of `f` in `t` at the point `(t, x)`. -/
theorem certificate {J : Set ℝ} (hJ : J.OrdConnected) (hn : J.Nontrivial) {a b : ℝ}
    (hab : a < b) {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (J ×ˢ Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ t ∈ J, HasDerivWithinAt (fun s => f s x) (f' t x) J t)
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (J ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ J) :
    -- the quotient is a value of the slope at some `t'` strictly between `t` and `t + h`,
    -- so not farther from `t` than `|h|`
    (∀ x ∈ Icc a b, ∀ h, h ≠ 0 → t + h ∈ J →
      ∃ t' ∈ J, t' ∈ uIoo t (t + h) ∧ |t' - t| < |h| ∧ (f (t + h) x - f t x) / h = f' t' x) ∧
    -- one `δ` serves for all `x`
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ h, h ≠ 0 → |h| < δ → t + h ∈ J →
      |(f (t + h) x - f t x) / h - f' t x| ≤ ε) ∧
    -- so the slope of the integral is the integral of the slope
    HasDerivWithinAt (fun s => ∫ x in a..b, f s x) (∫ x in a..b, f' t x) J t :=
  ⟨fun x hx _ h0 hth => quotient_between hJ (hd x hx) ht h0 hth,
    fun _ hε => Parameter.quotients_close hJ hn hd hf' ht hε,
    Parameter.exchange_parameter hJ hn hab hf hd hf' t ht⟩

end Arche.Developments.StairsAndDiagonal.Claim6
