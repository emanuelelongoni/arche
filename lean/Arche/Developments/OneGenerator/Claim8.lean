import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim8

/-!
Certificate for the claim `m8` of `dev.mod.first.cyclic.one-element`, stated in the section
"Any linear map". The ring need not be commutative, and a left ideal is a submodule of the module `R`.
-/

/-- The claim `m8`. -/
theorem certificate (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (I : Submodule R R) :
    -- `f ↦ f(1 + I)` is a one to one correspondence between the linear maps `R/I → M` and the `x` in `M`
    -- that all elements of `I` send to `0`
    ∃ e : ((R ⧸ I) →ₗ[R] M) ≃ {x : M // ∀ r ∈ I, r • x = 0},
      (∀ f, (e f : M) = f (Submodule.Quotient.mk 1)) ∧
      -- and `f(r + I) = rx`
      (∀ f (r : R), f (Submodule.Quotient.mk r) = r • (e f : M)) ∧
      ∀ x (r : R), e.symm x (Submodule.Quotient.mk r) = r • (x : M) := by
  have val : ∀ (f : (R ⧸ I) →ₗ[R] M) (r : R),
      f (Submodule.Quotient.mk r) = r • f (Submodule.Quotient.mk 1) := fun f r => by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨{ toFun := fun f => ⟨f (Submodule.Quotient.mk 1), fun r hr => ?_⟩
            invFun := fun x => I.liftQ (LinearMap.toSpanSingleton R M x.1) fun r hr => x.2 r hr
            left_inv := fun f => ?_
            right_inv := fun x => Subtype.ext (one_smul R x.1) },
    fun _ => rfl, val, fun _ _ => rfl⟩
  · rw [← val, (Submodule.Quotient.mk_eq_zero I).2 hr, map_zero]
  · refine LinearMap.ext fun y => ?_
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (val f r).symm

end Arche.Developments.OneGenerator.Claim8
