import Mathlib
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Volume
open Real Metric

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem image_bound {n : ℕ} {U Q : Set (Space n)} {φ : Space n → Space n}
    (hu : IsOpen U) (hq : MeasurableSet Q) (hs : Q ⊆ U)
    (hd : DifferentiableOn ℝ φ U) :
    volume (φ '' Q) ≤ ∫⁻ x in Q, ENNReal.ofReal |(fderiv ℝ φ x).det| := by
  apply addHaar_image_le_lintegral_abs_det_fderiv volume hq
  exact fun x hx => (hd.differentiableAt (hu.mem_nhds (hs hx))).hasFDerivAt.hasFDerivWithinAt

theorem sphere_area (n : ℕ) :
    (volume : Measure (Space n)).toSphere.real univ =
    n * volume.real (ball (0 : Space n) 1) := by
  simp [Space]

theorem bell :
    (∫ x : ℝ, exp (-(x^2))) = √π ∧
    (volume : Measure (Space 4)).toSphere.real univ = 2 * π^2 := by
  constructor
  · simpa using integral_gaussian 1
  · rw [sphere_area, measureReal_def, InnerProductSpace.volume_ball_of_dim_even
      (k := 2) (by simp [Space])]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Volume
