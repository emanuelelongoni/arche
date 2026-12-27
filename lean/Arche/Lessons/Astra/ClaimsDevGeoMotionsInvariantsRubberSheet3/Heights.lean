import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet3.Heights

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The whole perpendicular through P to QR. -/
def height (P Q R : Plane) : Set Plane := {x | inner ℝ (x-P) (R-Q) = 0}

/-- Quantify over ordered triangles so each of the three vertices occurs first.
The two edges at Q must be independent. -/
def transports (f : Plane → Plane) : Prop :=
  ∀ P Q R : Plane, LinearIndependent ℝ ![P-Q,R-Q] →
    f '' height P Q R = height (f P) (f Q) (f R)

theorem certificate (A : Plane ≃ₗ[ℝ] Plane) (b : Plane) :
    let f := fun x => A x + b
    transports f ↔ ∃ c : ℝ, 0 < c ∧ ∀ x y, ‖f x - f y‖ = c * ‖x-y‖ := by
  intro f
  have diff (x y : Plane) : f x - f y = A (x-y) := by
    simp [f]
  constructor
  · intro h
    have perp (x y : Plane) (hxy : inner ℝ x y = 0) : inner ℝ (A x) (A y) = 0 := by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have tri : LinearIndependent ℝ ![x-0,y-0] := by
        rw [sub_zero, sub_zero, linearIndependent_fin2]
        refine ⟨hy, ?_⟩
        intro a ha
        change a • y = x at ha
        have hxx : inner ℝ x x = 0 := by
          calc
            _ = inner ℝ x (a • y) := by rw [ha]
            _ = 0 := by rw [inner_smul_right, hxy, mul_zero]
        exact hx (inner_self_eq_zero.mp hxx)
      have m : f 0 ∈ height (f x) (f 0) (f y) := by
        rw [← h x 0 y tri]
        exact ⟨0, by simp [height, hxy], rfl⟩
      change inner ℝ (f 0 - f x) (f y - f 0) = 0 at m
      simpa [diff] using m
    obtain ⟨w, hw⟩ := exists_ne (0 : Plane)
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have un : u ≠ 0 := by intro e; simp [e] at hu
    refine ⟨‖A u‖, norm_pos_iff.mpr (by simpa using un), ?_⟩
    intro x y
    rw [diff]
    let v := ‖x-y‖ • u
    have hv : ‖x-y‖ = ‖v‖ := by simp [v, norm_smul, hu]
    have e := perp _ _ ((real_inner_add_sub_eq_zero_iff _ _).mpr hv)
    rw [map_add, map_sub A (x-y) v, real_inner_add_sub_eq_zero_iff] at e
    rw [e]
    simp [v, norm_smul, mul_comm]
  · rintro ⟨c, hc, scale⟩
    have normA (x : Plane) : ‖A x‖ = c * ‖x‖ := by
      simpa [diff] using scale x 0
    have iffHeight (x P Q R : Plane) : f x ∈ height (f P) (f Q) (f R) ↔ x ∈ height P Q R := by
      simp only [height, Set.mem_ofPred_eq, diff]
      have dot (u v : Plane) : inner ℝ (A u) (A v) = c^2 * inner ℝ u v := by
        have e := norm_sub_sq_real (A u) (A v)
        rw [← map_sub, normA, normA, normA, mul_pow, norm_sub_sq_real] at e
        linarith only [e]
      rw [dot, mul_eq_zero]
      simp [hc.ne']
    intro P Q R _
    ext z
    obtain ⟨x, rfl⟩ : ∃ x, f x = z := ⟨A.symm (z-b), by simp [f]⟩
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← e]
      exact (iffHeight y P Q R).mpr hy
    · exact fun hz => ⟨x, (iffHeight x P Q R).mp hz, rfl⟩
end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet3.Heights
