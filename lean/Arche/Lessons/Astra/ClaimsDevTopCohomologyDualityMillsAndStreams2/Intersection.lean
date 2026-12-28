import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Intersection
noncomputable section

/-- The oriented intersection pairing on integral classes. -/
theorem signedCrossings {H : Type*} [AddCommGroup H]
    (B : H →ₗ[ℤ] H →ₗ[ℤ] ℤ) (alt : ∀ x, B x x = 0)
    (p q r s : H) (hpq : B p q = 1)
    (hr : r = (2 : ℤ) • p + (3 : ℤ) • q) (hs : s = p - q) :
    B r s = -5 := by
  have h := alt (p + q)
  simp only [map_add, LinearMap.add_apply, alt p, alt q, hpq] at h
  have hqp : B q p = -1 := by omega
  rw [hr, hs]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    alt p, alt q, hpq, hqp, smul_eq_mul]
  norm_num

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Intersection
