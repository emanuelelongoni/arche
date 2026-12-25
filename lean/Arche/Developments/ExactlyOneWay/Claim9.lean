import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim9

/-!
Certificate for the claim `m9` of `dev.mod.free.basis.exactly-one-way`, stated in the problem
"A linear map is a list of numbers".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Polynomial

/-- A linear map out of the polynomials is determined by the images of the powers of `X`. -/
theorem ext_powers {N : Type*} [AddCommGroup N] [Module ℝ N] {f g : ℝ[X] →ₗ[ℝ] N}
    (h : ∀ n : ℕ, f (X ^ n) = g (X ^ n)) : f = g :=
  (basisMonomials ℝ).ext fun n => by
    rw [coe_basisMonomials]
    simpa only [monomial_one_right_eq_X_pow] using h n

/-- The integral from `0` to `1`. -/
noncomputable def integral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (0 : ℝ)..1, p.eval x
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact intervalIntegral.integral_const_mul _ _

theorem integral_power (n : ℕ) : integral (X ^ n) = 1 / (n + 1) := by
  change ∫ x in (0 : ℝ)..1, (X ^ n : ℝ[X]).eval x = _
  simp [integral_pow]

/-- The claim `m9`. -/
theorem certificate :
    -- (a) the integral is linear, has these values, and is the only linear map that has them
    ((∀ p : ℝ[X], integral p = ∫ x in (0 : ℝ)..1, p.eval x) ∧
      ∀ f : ℝ[X] →ₗ[ℝ] ℝ, (∀ n : ℕ, f (X ^ n) = 1 / (n + 1)) ↔ f = integral) ∧
    -- (b)
    (∀ (c : ℝ) (f : ℝ[X] → ℝ),
      ((∃ g : ℝ[X] →ₗ[ℝ] ℝ, ⇑g = f) ∧ ∀ p : ℝ[X], f (X * p) = c * f p) ↔
        ∃ s : ℝ, ∀ p : ℝ[X], f p = s * p.eval c) ∧
    -- (c) `derivative` is the derivative of calculus, and the only linear map with the two properties
    (∀ (p : ℝ[X]) (x : ℝ), (derivative p).eval x = deriv (fun y => p.eval y) x) ∧
    ∀ D : ℝ[X] →ₗ[ℝ] ℝ[X], (D 1 = 0 ∧ ∀ p : ℝ[X], D (X * p) = p + X * D p) ↔ D = derivative := by
  refine ⟨⟨fun _ => rfl, fun f => ⟨fun h => ext_powers fun n => (h n).trans (integral_power n).symm,
    ?_⟩⟩, fun c f => ⟨?_, ?_⟩, fun p x => p.deriv.symm, fun D => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact integral_power
  · rintro ⟨⟨g, rfl⟩, h⟩
    refine ⟨g 1, fun p => ?_⟩
    have e : g = g 1 • leval c := ext_powers fun n => by
      induction n with
      | zero => simp [leval]
      | succ n ih =>
        rw [pow_succ', h, ih]
        simp only [LinearMap.smul_apply, leval_apply, eval_mul, eval_X, smul_eq_mul]
        ring
    exact LinearMap.congr_fun e p
  · rintro ⟨s, h⟩
    refine ⟨⟨s • leval c, funext fun p => (h p).symm⟩, fun p => ?_⟩
    rw [h, h, eval_mul, eval_X]
    ring
  · rintro ⟨h₁, h₂⟩
    refine ext_powers fun n => ?_
    induction n with
    | zero => rw [pow_zero, h₁, derivative_one]
    | succ n ih => rw [pow_succ', h₂, ih, derivative_mul, derivative_X, one_mul]
  · rintro rfl
    exact ⟨derivative_one, fun p => by rw [derivative_mul, derivative_X, one_mul]⟩

end Arche.Developments.ExactlyOneWay.Claim9
