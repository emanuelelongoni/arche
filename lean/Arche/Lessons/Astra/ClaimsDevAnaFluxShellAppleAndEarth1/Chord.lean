import Mathlib.Geometry.Euclidean.Triangle

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Chord

open InnerProductGeometry

/-- For any chord AB, compare the inward radius and the direction towards
the other endpoint. This does not depend on where P lies along the chord. -/
theorem angles {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C A B : E) (h : ‖A - C‖ = ‖B - C‖) :
    angle (B - A) (C - A) = angle (A - B) (C - B) := by
  have radii : ‖C - A‖ = ‖C - B‖ := by rw [norm_sub_rev, h, norm_sub_rev B C]
  rw [angle_comm (B - A), angle_comm (A - B)]
  simpa only [sub_sub_sub_cancel_left] using angle_sub_eq_angle_sub_rev_of_norm_eq radii

end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Chord
