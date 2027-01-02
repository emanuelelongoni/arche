import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Projection

/-- State the unique preimage among all triples, so that the three distractors
are excluded even without assuming that each is on the sphere. -/
theorem project (x y z : ℝ) :
    (x^2 + y^2 + z^2 = 1 ∧ z ≠ 1 ∧ x / (1 - z) = 1 ∧ y / (1 - z) = 1) ↔
      x = 2/3 ∧ y = 2/3 ∧ z = 1/3 := by
  constructor
  · rintro ⟨eq, hz, hx, hy⟩
    have d := sub_ne_zero.mpr (Ne.symm hz)
    rw [div_eq_iff d, one_mul] at hx hy
    rw [hx, hy] at eq
    have p : (1 - z) * (1 - 3*z) = 0 := by linear_combination eq
    have t := (mul_eq_zero.mp p).resolve_left d
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Projection
