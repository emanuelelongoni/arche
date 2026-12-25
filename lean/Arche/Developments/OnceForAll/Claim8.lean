import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim8
open Polynomial

/-!
Certificate for the claim `m8` of `dev.alg.structures.first.once-for-all`, the problem "Polynomials
that vanish at two places". `ℝ[X]` is the vector space `V` of all polynomials with real coefficients,
and `V ⧸ U` is its quotient by a subspace `U`.
-/

/-- `p ↦ (p(1), p(2))`. -/
noncomputable def values : ℝ[X] →ₗ[ℝ] ℝ × ℝ := (leval 1).prod (leval 2)

/-- `p ↦ (p(1), p'(1))`. -/
noncomputable def valueAndSlope : ℝ[X] →ₗ[ℝ] ℝ × ℝ := (leval 1).prod ((leval 1).comp derivative)

/-- What both parts of the problem say of a linear map `f` from `V` to the plane, its kernel `U`, and
two polynomials `p` and `q`. -/
def Describes (f : ℝ[X] →ₗ[ℝ] ℝ × ℝ) (U : Submodule ℝ ℝ[X]) (p q : ℝ[X]) : Prop :=
  -- `p` goes to `(1, 0)` and `q` to `(0, 1)`, and the map is onto
  f p = (1, 0) ∧ f q = (0, 1) ∧ Function.Surjective f ∧
  -- the kernel is `U`: two polynomials have the same value exactly when their difference lies in `U`
  LinearMap.ker f = U ∧ (∀ a b, f a = f b ↔ a - b ∈ U) ∧
  -- `V/U` is isomorphic to the plane, and the class of `a` goes to `f a`
  (∃ e : (ℝ[X] ⧸ U) ≃ₗ[ℝ] ℝ × ℝ, ∀ a, e (U.mkQ a) = f a) ∧
  -- the classes of `p` and `q` are a basis of `V/U`
  ∃ b : Module.Basis (Fin 2) ℝ (ℝ[X] ⧸ U), b 0 = U.mkQ p ∧ b 1 = U.mkQ q

/-- If `p` goes to `(1, 0)` and `q` to `(0, 1)`, the rest follows. -/
theorem describes {f : ℝ[X] →ₗ[ℝ] ℝ × ℝ} {U : Submodule ℝ ℝ[X]} {p q : ℝ[X]}
    (hU : LinearMap.ker f = U) (hp : f p = (1, 0)) (hq : f q = (0, 1)) : Describes f U p q := by
  subst hU
  have onto : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨x • p + y • q, by simp [hp, hq]⟩
  let e := f.quotKerEquivOfSurjective onto
  have he : ∀ a, e ((LinearMap.ker f).mkQ a) = f a := fun _ => rfl
  refine ⟨hp, hq, onto, rfl, fun a b => ?_, ⟨e, he⟩,
    (Module.Basis.finTwoProd ℝ).map e.symm, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  · rw [Module.Basis.map_apply, Module.Basis.finTwoProd_zero, LinearEquiv.symm_apply_eq, he, hp]
  · rw [Module.Basis.map_apply, Module.Basis.finTwoProd_one, LinearEquiv.symm_apply_eq, he, hq]

/-- The claim `m8`. -/
theorem certificate :
    -- `p ↦ (p(1), p(2))`, the polynomials with `p(1) = p(2) = 0`, and `2 - x` and `x - 1`
    (∃ (f : ℝ[X] →ₗ[ℝ] ℝ × ℝ) (U : Submodule ℝ ℝ[X]), (∀ p, f p = (p.eval 1, p.eval 2)) ∧
      (∀ p, p ∈ U ↔ p.eval 1 = 0 ∧ p.eval 2 = 0) ∧ Describes f U (2 - X) (X - 1)) ∧
    -- `p ↦ (p(1), p'(1))`, the polynomials with `p(1) = p'(1) = 0`, and `1` and `x - 1`
    ∃ (f : ℝ[X] →ₗ[ℝ] ℝ × ℝ) (U : Submodule ℝ ℝ[X]),
      (∀ p, f p = (p.eval 1, p.derivative.eval 1)) ∧
      (∀ p, p ∈ U ↔ p.eval 1 = 0 ∧ p.derivative.eval 1 = 0) ∧ Describes f U 1 (X - 1) := by
  have h1 : ∀ p, values p = (p.eval 1, p.eval 2) := fun _ => rfl
  have h2 : ∀ p, valueAndSlope p = (p.eval 1, p.derivative.eval 1) := fun _ => rfl
  refine ⟨⟨values, _, h1, fun p => ?_, describes rfl ?_ ?_⟩,
    ⟨valueAndSlope, _, h2, fun p => ?_, describes rfl ?_ ?_⟩⟩
  · rw [LinearMap.mem_ker, h1, Prod.mk_eq_zero]
  · rw [h1]; norm_num
  · rw [h1]; norm_num
  · rw [LinearMap.mem_ker, h2, Prod.mk_eq_zero]
  · rw [h2]; simp
  · rw [h2]; simp

end Arche.Developments.OnceForAll.Claim8
