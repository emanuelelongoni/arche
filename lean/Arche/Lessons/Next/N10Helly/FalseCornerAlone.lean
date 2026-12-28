import Arche.Lessons.Convex.Extreme
import Arche.Lessons.Next.N10Helly.SharedB
import TauCeti.Analysis.Convex.Caratheodory

/-! Certificate for `geo.helly.false-corner-alone.witness`: the convex hull of two discs. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N10Helly.FalseCornerAlone
open Metric Set
open scoped RealInnerProductSpace
open Arche.Lessons.Convex.Extreme (corners)
open SharedB

/-- The two discs. -/
def coins : Set Plane := closedBall !₂[-1, 0] 1 ∪ closedBall !₂[1, 0] 1

/-- The rubber band around the coins, with what is inside. -/
def C : Set Plane := convexHull ℝ coins

/-- The corner. -/
def e : Plane := !₂[1, 1]

lemma left_iff (v : Plane) : v ∈ closedBall !₂[-1, 0] 1 ↔ (v 0 + 1) ^ 2 + v 1 ^ 2 ≤ 1 := by
  rw [mem_disc zero_le_one]; simp

lemma right_iff (v : Plane) : v ∈ closedBall !₂[1, 0] 1 ↔ (v 0 - 1) ^ 2 + v 1 ^ 2 ≤ 1 := by
  rw [mem_disc zero_le_one]; simp

lemma compact_C : IsCompact C :=
  ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).convexHull

/-- All points of `C` have a second coordinate of at most `1`, and those with the second coordinate
`1` lie between `(-1, 1)` and `(1, 1)`, because each disc has only one point of this height. -/
lemma height {v : Plane} (hv : v ∈ C) : v 1 ≤ 1 ∧ (v 1 = 1 → -1 ≤ v 0 ∧ v 0 ≤ 1) := by
  refine convexHull_min (t := {v : Plane | v 1 ≤ 1 ∧ (v 1 = 1 → -1 ≤ v 0 ∧ v 0 ≤ 1)}) ?_ ?_ hv
  · rintro v (h | h)
    · rw [left_iff] at h
      refine ⟨by nlinarith [sq_nonneg (v 0 + 1)], fun h1 => ?_⟩
      have : v 0 + 1 = 0 := by
        rw [h1] at h; exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (v 0 + 1)])
      constructor <;> linarith
    · rw [right_iff] at h
      refine ⟨by nlinarith [sq_nonneg (v 0 - 1)], fun h1 => ?_⟩
      have : v 0 - 1 = 0 := by
        rw [h1] at h; exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (v 0 - 1)])
      constructor <;> linarith
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, fun h => ?_⟩
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simp only [zero_mul, one_mul, zero_add] at h ⊢
      exact hy' h
    rcases ht.eq_or_lt with rfl | ht
    · obtain rfl : s = 1 := by linarith
      simp only [zero_mul, one_mul, add_zero] at h ⊢
      exact hx' h
    have a : x 1 = 1 := by
      by_contra k
      nlinarith [mul_pos hs (sub_pos.2 (lt_of_le_of_ne hx k)), mul_nonneg ht.le (sub_nonneg.2 hy)]
    have b : y 1 = 1 := by
      by_contra k
      nlinarith [mul_pos ht (sub_pos.2 (lt_of_le_of_ne hy k)), mul_nonneg hs.le (sub_nonneg.2 hx)]
    obtain ⟨p, q⟩ := hx' a
    obtain ⟨p', q'⟩ := hy' b
    constructor <;> nlinarith

lemma e_mem : e ∈ C := subset_convexHull ℝ _ (Or.inr ((right_iff _).2 (by simp [e])))

lemma left_mem : (!₂[-1, 1] : Plane) ∈ C :=
  subset_convexHull ℝ _ (Or.inl ((left_iff _).2 (by simp)))

/-- The points of `C` with the second coordinate `1` are those from `(-1, 1)` to `(1, 1)`. -/
lemma top_eq : C ∩ {v | v 1 = 1} = segment ℝ !₂[-1, 1] e := by
  ext v
  constructor
  · rintro ⟨hv, h1⟩
    have h1 : v 1 = 1 := h1
    obtain ⟨p, q⟩ := (height hv).2 h1
    refine ⟨(1 - v 0) / 2, (1 + v 0) / 2, by linarith, by linarith, by ring, ?_⟩
    refine plane_ext ?_ ?_ <;> simp [e, h1] <;> ring
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨convex_convexHull ℝ _ left_mem e_mem hs ht hst, by simp [e, hst]⟩

/-- The point `e` is extreme. -/
lemma e_corner : e ∈ corners C := by
  refine ⟨e_mem, fun x hx y hy h => ?_⟩
  have h0 : 2 * 1 = x 0 + y 0 := by simpa [e] using congrArg (fun v : Plane => v 0) h
  have h1 : 2 * 1 = x 1 + y 1 := by simpa [e] using congrArg (fun v : Plane => v 1) h
  obtain ⟨hx1, hx0⟩ := height hx
  obtain ⟨hy1, hy0⟩ := height hy
  have x1 : x 1 = 1 := by linarith
  have y1 : y 1 = 1 := by linarith
  have := hx0 x1
  have := hy0 y1
  exact ⟨plane_ext (by simp [e]; linarith) (by simp [e, x1]),
    plane_ext (by simp [e]; linarith) (by simp [e, y1])⟩

/-- A wall through `e` with `C` on one side is the line of height `1`: on the disc around `(1, 0)`
the product with `u` is greatest at `(1, 0) + u / |u|`. -/
lemma wall {u : Plane} (hu : u ≠ 0) (h : ∀ y ∈ C, ⟪u, y⟫ ≤ ⟪u, e⟫) :
    0 < u 1 ∧ u = u 1 • !₂[0, 1] := by
  have pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have mem : !₂[1, 0] + ‖u‖⁻¹ • u ∈ C := by
    refine subset_convexHull ℝ _ (Or.inr ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ pos.ne']
  have k := h _ mem
  have top : ⟪u, (!₂[1, 0] : Plane) + ‖u‖⁻¹ • u⟫ = u 0 + ‖u‖ := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_plane]
    field_simp
    simp
  have right : ⟪u, e⟫ = u 0 + u 1 := by simp [inner_plane, e]
  have le : ‖u‖ ≤ u 1 := by linarith
  have sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_plane]; ring
  have zero : u 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (u 0)])
  exact ⟨pos.trans_le le, plane_ext (by simp [zero]) (by simp)⟩

/-- `geo.helly.false-corner-alone.witness`. The convex hull `C` of the two discs is compact and
convex, and `e = (1, 1)` is an extreme point of it. Every `u ≠ 0` with `u · y ≤ u · e` on `C` is a
positive multiple of `(0, 1)`, so that `(-1, 1)` is on the same wall. So no `u` has the property of
the claim, and the claim is false. Last, `C` meets the wall in the segment from `(-1, 1)` to `e`, and
in this segment a second wall separates `e` from all other points. -/
theorem false_corner_alone :
    IsCompact C ∧ Convex ℝ C ∧ e ∈ corners C ∧
    (∀ u : Plane, u ≠ 0 → (∀ y ∈ C, ⟪u, y⟫ ≤ ⟪u, e⟫) →
      (∃ s : ℝ, 0 < s ∧ u = s • !₂[0, 1]) ∧ (!₂[-1, 1] : Plane) ∈ C ∧
        ⟪u, (!₂[-1, 1] : Plane)⟫ = ⟪u, e⟫) ∧
    (¬ ∃ u : Plane, ∀ y ∈ C, y ≠ e → ⟪u, y⟫ < ⟪u, e⟫) ∧
    (¬ ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → Convex ℝ K →
      ∀ c ∈ corners K, ∃ u : EuclideanSpace ℝ (Fin n), ∀ y ∈ K, y ≠ c → ⟪u, y⟫ < ⟪u, c⟫) ∧
    (C ∩ {v | v 1 = 1} = segment ℝ !₂[-1, 1] e ∧ e ∈ corners (C ∩ {v | v 1 = 1}) ∧
      ∃ u : Plane, ∀ y ∈ C ∩ {v | v 1 = 1}, y ≠ e → ⟪u, y⟫ < ⟪u, e⟫) := by
  have same : ∀ u : Plane, u ≠ 0 → (∀ y ∈ C, ⟪u, y⟫ ≤ ⟪u, e⟫) →
      ⟪u, (!₂[-1, 1] : Plane)⟫ = ⟪u, e⟫ := fun u hu h => by
    rw [(wall hu h).2]; simp [inner_plane, e]
  have ne : (!₂[-1, 1] : Plane) ≠ e := fun h => by
    have : (-1 : ℝ) = 1 := by simpa [e] using congrArg (fun v : Plane => v 0) h
    norm_num at this
  have none : ¬ ∃ u : Plane, ∀ y ∈ C, y ≠ e → ⟪u, y⟫ < ⟪u, e⟫ := by
    rintro ⟨u, h⟩
    have l := h _ left_mem ne
    by_cases hu : u = 0
    · simp [hu] at l
    · refine l.ne (same u hu fun y hy => ?_)
      by_cases hye : y = e
      · rw [hye]
      · exact (h y hy hye).le
  refine ⟨compact_C, convex_convexHull ℝ _, e_corner,
    fun u hu h => ⟨⟨u 1, wall hu h⟩, left_mem, same u hu h⟩, none,
    fun h => none (h 2 C compact_C (convex_convexHull ℝ _) e e_corner), top_eq,
    ⟨⟨e_mem, by simp [e]⟩, fun x hx y hy => e_corner.2 x hx.1 y hy.1⟩, !₂[1, 0], ?_⟩
  rintro y ⟨hy, hy1⟩ hye
  have hy1 : y 1 = 1 := hy1
  have := ((height hy).2 hy1).2
  have : y 0 ≠ 1 := fun h => hye (plane_ext (by simp [e, h]) (by simp [e, hy1]))
  simpa [inner_plane, e] using lt_of_le_of_ne ‹_› this

end Arche.Lessons.Next.N10Helly.FalseCornerAlone
