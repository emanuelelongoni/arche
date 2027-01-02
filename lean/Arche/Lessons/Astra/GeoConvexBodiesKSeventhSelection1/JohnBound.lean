import Arche.Lessons.DiscreteGeometry.John
import Arche.Lessons.ConvexBodies.Distance

namespace Arche.Lessons.Astra.GeoConvexBodiesKSeventhSelection1.JohnBound

open Metric Set Arche.Lessons.DiscreteGeometry.John
open Arche.Lessons.ConvexBodies.Distance
open scoped Pointwise

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

private theorem toEuclidean (hn : 1 ≤ n) (hX : Module.finrank ℝ X = n) :
    d X (EuclideanSpace ℝ (Fin n)) ≤ Real.sqrt n := by
  let V := EuclideanSpace ℝ (Fin n)
  have hV : Module.finrank ℝ V = n := by simp [V]
  let : FiniteDimensional ℝ X := Module.finite_of_finrank_pos (by omega)
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  -- Transfer the closed unit ball to Euclidean coordinates.
  let e : X ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (hX.trans hV.symm)
  let K := e '' closedBall (0 : X) 1
  have compact : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have convex : Convex ℝ K :=
    (convex_closedBall (0 : X) 1).linear_image e.toLinearEquiv.toLinearMap
  have inside : (interior K).Nonempty := by
    refine ⟨e 0, interior_maximal (image_mono ball_subset_closedBall)
      (e.isOpenMap _ isOpen_ball) ?_⟩
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  have symm : K = -K := by
    have neg : ∀ x ∈ K, -x ∈ K := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, by simpa [mem_closedBall] using hx, map_neg e x⟩
    ext x
    change x ∈ K ↔ -x ∈ K
    exact ⟨neg x, fun h => by simpa using neg _ h⟩
  -- Pull the two inclusions back by the inverse of the ellipsoid map.
  obtain ⟨⟨S, hS, _⟩, bounds⟩ := john compact convex inside
  obtain ⟨c, A, rfl⟩ := hS.1.form
  obtain ⟨hc, outer⟩ := (bounds c A hS).2 symm
  subst c
  let T := e.toLinearEquiv.trans A.symm
  have pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by have : 0 < n := hn; positivity)
  apply (banach_mazur hn hX hV hV).2.1 T
  apply (balls_iff T pos).2
  constructor
  · intro y hy
    have h : (0 : V) + A y ∈ K := (largest_iff.mp hS).1 y
      (by simpa [mem_closedBall] using hy)
    rw [zero_add] at h
    obtain ⟨x, hx, he⟩ := h
    exact ⟨x, hx, show A.symm (e x) = y by rw [he, A.symm_apply_apply]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := outer (show e x ∈ K from ⟨x, hx, rfl⟩)
    exact ⟨y, hy, show Real.sqrt n • y = A.symm (e x) by
      rw [← he, map_smul, A.symm_apply_apply]⟩

/-- geo.convex-bodies.john-bound.proof -/
theorem certificate (hn : 1 ≤ n) (hX : Module.finrank ℝ X = n)
    (hY : Module.finrank ℝ Y = n) :
    d X (EuclideanSpace ℝ (Fin n)) ≤ Real.sqrt n ∧ d X Y ≤ (n : ℝ) := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hx := toEuclidean hn hX
  have hy := toEuclidean hn hY
  have facts := banach_mazur hn hV hY hX
  refine ⟨hx, (banach_mazur hn hX hV hY).2.2.2.2.2.trans ?_⟩
  rw [facts.2.2.2.2.1, ← Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact mul_le_mul hx hy (zero_le_one.trans (banach_mazur hn hY hV hX).2.2.2.1.2.1)
    (Real.sqrt_nonneg _)

end Arche.Lessons.Astra.GeoConvexBodiesKSeventhSelection1.JohnBound
