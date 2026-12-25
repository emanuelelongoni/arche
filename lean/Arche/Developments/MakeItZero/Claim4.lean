import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.spaces.quotient.make-it-zero`:
the integral without limits as the inverse of an isomorphism.

Functions are functions from the real line to the real numbers.
-/

/-- The space of the differentiable functions on the real line. -/
def Diff : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Differentiable ℝ f}
  add_mem' hf hg := Differentiable.add hf hg
  zero_mem' := differentiable_const 0
  smul_mem' r _ hf := Differentiable.const_smul hf r

/-- The derivative, as a linear map from the differentiable functions to all functions. -/
noncomputable def D : Diff →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := deriv f.1
  map_add' f g := funext fun x => deriv_add (f.2 x) (g.2 x)
  map_smul' r f := funext fun x => deriv_const_smul r (f.2 x)

/-- The subspace of the constant functions. -/
def Constants : Submodule ℝ Diff where
  carrier := {f | ∃ c : ℝ, ∀ x, f.1 x = c}
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun x => congrArg₂ (· + ·) (hc x) (hd x)⟩
  zero_mem' := ⟨0, fun _ => rfl⟩
  smul_mem' := by
    rintro r f ⟨c, hc⟩
    exact ⟨r * c, fun x => congrArg (r * ·) (hc x)⟩

theorem ker_D : LinearMap.ker D = Constants := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨f.1 0, fun x => is_const_of_deriv_eq_zero f.2 (fun y => congrFun h y) x 0⟩
  · rintro ⟨c, hc⟩
    have : f.1 = fun _ => c := funext hc
    change deriv f.1 = 0
    rw [this]
    exact funext fun x => deriv_const x c

/-- The isomorphism from the differentiable functions up to constants to the derivatives. -/
noncomputable def iso : (Diff ⧸ Constants) ≃ₗ[ℝ] LinearMap.range D :=
  (Submodule.quotEquivOfEq _ _ ker_D.symm).trans D.quotKerEquivRange

theorem iso_mk (f : Diff) : (iso (Submodule.Quotient.mk f) : ℝ → ℝ) = deriv f.1 := rfl

/-- The claim `m4`. -/
theorem certificate :
    -- the derivative of a differentiable function is 0 exactly when the function is constant
    (∀ f : Diff, D f = deriv f.1) ∧ LinearMap.ker D = Constants ∧
    -- `D` gives an isomorphism from the quotient by the constants to the image of `D`
    ∃ e : (Diff ⧸ Constants) ≃ₗ[ℝ] LinearMap.range D,
      (∀ f : Diff, (e (Submodule.Quotient.mk f) : ℝ → ℝ) = D f) ∧
      -- its inverse sends `g` to the coset that consists of all `f` with the derivative `g`
      (∀ (g : LinearMap.range D) (f : Diff),
        Submodule.Quotient.mk f = e.symm g ↔ deriv f.1 = g) ∧
      -- and the inverse is linear
      (∀ (r s : ℝ) (g h : LinearMap.range D),
        e.symm (r • g + s • h) = r • e.symm g + s • e.symm h) := by
  refine ⟨fun _ => rfl, ker_D, iso, iso_mk, fun g f => ?_, fun r s g h => ?_⟩
  · rw [LinearEquiv.eq_symm_apply, ← iso_mk, Subtype.ext_iff]
  · rw [map_add, map_smul, map_smul]

end Arche.Developments.MakeItZero.Claim4
