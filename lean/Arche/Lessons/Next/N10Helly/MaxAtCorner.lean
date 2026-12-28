import Arche.Lessons.Convex.Extreme

/-! Certificate for `geo.helly.max-at-corner.proof`. An extreme point of `C` is a point `e` of `C`
that is the middle of `x, y ∈ C` only for `x = y = e` (`Convex.Extreme.corners`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N10Helly.MaxAtCorner
open Finset
open Arche.Lessons.Convex.Extreme (corners extreme)

/-- Convexity of `f`, extended from two points to finitely many. -/
lemma average_le {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] {C : Set E} {f : E → ℝ}
    (cv : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y)
    {t : ι → ℝ} {e : ι → E} (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1) (he : ∀ i, e i ∈ C) :
    f (∑ i, t i • e i) ≤ ∑ i, t i * f (e i) := by
  have c : ConvexOn ℝ C f := ⟨cv, fun x hx y hy a b ha hb hab => by
    obtain rfl : b = 1 - a := by linarith
    simpa only [smul_eq_mul] using hf x hx y hy a ha (by linarith)⟩
  simpa only [smul_eq_mul] using c.map_sum_le (fun i _ => h0 i) h1 (fun i _ => he i)

/-- `geo.helly.max-at-corner.proof`. A continuous convex function on a compact convex set `C` that
is not empty takes its greatest value on `C` at an extreme point of `C`. -/
theorem max_at_corner {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hc : IsCompact C)
    (cv : Convex ℝ C) (ne : C.Nonempty) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (cf : ContinuousOn f C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y) :
    ∃ e ∈ corners C, ∀ y ∈ C, f y ≤ f e := by
  -- `f` has a greatest value at some `x ∈ C`
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ne cf
  -- `x` is an average of extreme points
  have hx' : x ∈ convexHull ℝ (corners C) := extreme hc cv ▸ hx
  obtain ⟨ι, _, t, e, h0, h1, he, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx'
  have le : f x ≤ ∑ i, t i * f (e i) := by
    conv_lhs => rw [← hsum]
    exact average_le cv hf h0 h1 fun i => (he i).1
  -- the average is at most the greatest of the values `f (e i)`, and this is at most `f x`
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => f (e i)
  have le' : ∑ j, t j * f (e j) ≤ f (e i) :=
    calc ∑ j, t j * f (e j) ≤ ∑ j, t j * f (e i) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (h0 j)
      _ = f (e i) := by rw [← sum_mul, h1, one_mul]
  have eq : f (e i) = f x := le_antisymm (hmax (he i).1) (le.trans le')
  exact ⟨e i, he i, fun y hy => eq ▸ hmax hy⟩

end Arche.Lessons.Next.N10Helly.MaxAtCorner
