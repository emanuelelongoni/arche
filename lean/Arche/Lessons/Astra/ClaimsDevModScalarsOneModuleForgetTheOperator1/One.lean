import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.One
noncomputable section
theorem certificate {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (v : M) (u : M →ₗ[R] R) (hu : u v = 1) (C : M → M)
    (hc : ∀ f : M →ₗ[R] M, Function.Commute C f) :
    (∀ m, C m = u (C v) • m) ∧
      (∀ r : R, (∀ m, C m = r • m) → r = u (C v)) := by
  constructor
  · intro m
    have h := hc ((LinearMap.toSpanSingleton R M m).comp u) v
    change C (u v • m) = u (C v) • m at h
    simpa only [hu,one_smul] using h
  · intro r hr
    rw [hr v,map_smul,hu,smul_eq_mul,mul_one]
end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.One
