import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Certificate for `geo.helly.farthest.proof`: a farthest point of a convex set has a wall that
touches the set only there. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N10Helly.Farthest
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {z e : E}

/-- Step 1. The wall touches `C` only in `e`: with `u = e - z` and `v = y - z` the number `|v - u|²`
is positive and at most `2 |u|² - 2 u · v`. -/
lemma step1 (far : ∀ y ∈ C, ‖y - z‖ ≤ ‖e - z‖) {y : E} (hy : y ∈ C) (ne : y ≠ e) :
    ⟪e - z, y⟫ < ⟪e - z, e⟫ := by
  obtain ⟨u, hu⟩ : ∃ u, u = e - z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - z := ⟨_, rfl⟩
  have le : ‖v‖ ≤ ‖u‖ := by rw [hu, hv]; exact far y hy
  have vu : v ≠ u := fun h => ne (sub_left_injective (by rw [← hu, ← hv, h] : y - z = e - z))
  have pos : 0 < ‖v - u‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 vu)) 2
  have expand : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 - 2 * ⟪u, v⟫ := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  have sq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg v) le 2
  have less : ⟪u, v⟫ < ⟪u, u⟫ := by rw [real_inner_self_eq_norm_sq]; linarith
  -- add `u · z` on both sides
  rw [← hu, show y = v + z by rw [hv]; abel, show e = u + z by rw [hu]; abel, inner_add_right,
    inner_add_right]
  linarith

/-- Step 2. The point `e` is extreme: `u · e` is the mean of `u · x` and `u · y`, and neither is
greater, so both are equal to it. -/
lemma step2 (far : ∀ y ∈ C, ‖y - z‖ ≤ ‖e - z‖) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (mid : e = (1 / 2 : ℝ) • (x + y)) : x = e ∧ y = e := by
  have wall (w : E) (hw : w ∈ C) : ⟪e - z, w⟫ ≤ ⟪e - z, e⟫ := by
    rcases eq_or_ne w e with rfl | h
    · exact le_rfl
    · exact (step1 far hw h).le
  have mean : ⟪e - z, e⟫ = 1 / 2 * (⟪e - z, x⟫ + ⟪e - z, y⟫) := by
    rw [← inner_add_right, ← inner_smul_right, ← mid]
  have touch (w : E) (hw : w ∈ C) (eq : ⟪e - z, w⟫ = ⟪e - z, e⟫) : w = e := by
    by_contra h
    exact (step1 far hw h).ne eq
  exact ⟨touch x hx (by linarith [wall x hx, wall y hy]),
    touch y hy (by linarith [wall x hx, wall y hy])⟩

/-- `geo.helly.farthest.proof`. Let `e` be a point of `C ⊆ ℝⁿ` with the greatest distance from `z`,
and `u = e - z`. Then `u · y < u · e` for all other points `y` of `C`, and `e` is an extreme point of
`C`: it is the middle of two points of `C` only if both are `e`. If `C` is compact and not empty,
there is such a point for every `z`. The convexity of `C` is not needed. -/
theorem farthest {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    (∀ e ∈ C, (∀ y ∈ C, ‖y - z‖ ≤ ‖e - z‖) →
      (∀ y ∈ C, y ≠ e → ⟪e - z, y⟫ < ⟪e - z, e⟫) ∧
      ∀ x ∈ C, ∀ y ∈ C, e = (1 / 2 : ℝ) • (x + y) → x = e ∧ y = e) ∧
    (IsCompact C → C.Nonempty → ∃ e ∈ C, ∀ y ∈ C, ‖y - z‖ ≤ ‖e - z‖) := by
  refine ⟨fun e _ far => ⟨fun y hy ne => step1 far hy ne, fun x hx y hy mid =>
    step2 far hx hy mid⟩, fun hc ne => ?_⟩
  -- Step 3. The continuous function `y ↦ |y - z|` has a greatest value on `C`.
  have cont : ContinuousOn (fun y => ‖y - z‖) C := by fun_prop
  obtain ⟨e, he, max⟩ := hc.exists_isMaxOn ne cont
  exact ⟨e, he, fun y hy => max hy⟩

end Arche.Lessons.Next.N10Helly.Farthest
