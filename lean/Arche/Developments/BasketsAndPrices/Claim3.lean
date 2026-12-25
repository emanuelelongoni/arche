import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.BasketsAndPrices.Claim3

open Module

/-!
Certificate for the claim `m3` of `dev.lin.dual.second.baskets-and-prices`, stated in the pause on
the map `x ↦ 2x`. The dual map of `f`, which sends a functional `g` to `g ∘ f`, is `f.dualMap`.
-/

/-- The map `x ↦ c x` from the real numbers to the real numbers. -/
noncomputable def times (c : ℝ) : ℝ →ₗ[ℝ] ℝ := c • LinearMap.id

theorem fit_times (φ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (c : ℝ) :
    (times c).dualMap ∘ₗ φ.toLinearMap ∘ₗ times c = c ^ 2 • φ.toLinearMap := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change φ (c • x) (c • y) = c ^ 2 * φ x y
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem two_not_fit (φ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) :
    (times 2).dualMap ∘ₗ φ.toLinearMap ∘ₗ times 2 ≠ φ.toLinearMap := by
  intro h
  rw [fit_times] at h
  have h3 : φ 1 = 0 := LinearMap.ext fun y => by
    have h1 : (2 : ℝ) ^ 2 * φ 1 y = φ 1 y := LinearMap.congr_fun (LinearMap.congr_fun h 1) y
    change φ 1 y = 0
    linarith
  exact one_ne_zero (φ.map_eq_zero_iff.1 h3)

/-- The claim `m3`. -/
theorem certificate :
    -- the map `times c` is `x ↦ c x`
    (∀ c x : ℝ, times c x = c * x) ∧
    -- `f^* ∘ φ ∘ f = c^2 φ` for `f(x) = c x`
    (∀ (φ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (c : ℝ),
      (times c).dualMap ∘ₗ φ.toLinearMap ∘ₗ times c = c ^ 2 • φ.toLinearMap) ∧
    -- for `c = 2` this is not `φ`
    (∀ φ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ,
      (times 2).dualMap ∘ₗ φ.toLinearMap ∘ₗ times 2 ≠ φ.toLinearMap) ∧
    -- no isomorphism `φ` fits all isomorphisms of the real numbers
    (¬ ∃ φ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, ∀ f : ℝ ≃ₗ[ℝ] ℝ,
      f.toLinearMap.dualMap ∘ₗ φ.toLinearMap ∘ₗ f.toLinearMap = φ.toLinearMap) := by
  refine ⟨fun _ _ => rfl, fit_times, two_not_fit, ?_⟩
  rintro ⟨φ, h⟩
  exact two_not_fit φ (h (LinearEquiv.smulOfNeZero ℝ ℝ 2 two_ne_zero))

end Arche.Developments.BasketsAndPrices.Claim3
