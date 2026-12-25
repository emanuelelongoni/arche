import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.spaces.quotient.make-it-zero`:
three heights without a common zero.

Triples and pairs of real numbers are functions on `Fin 3` and `Fin 2`.
-/

/-- The line `W` of all multiples of `(1, 1, 1)`. -/
def diagonal : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![1, 1, 1]}

/-- The linear map `(x, y, z) ↦ (y - x, z - y)`. -/
def differences : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 1 - v 0, v 2 - v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

theorem differences_surjective : Function.Surjective differences := by
  intro p
  refine ⟨![0, p 0, p 0 + p 1], ?_⟩
  ext i; fin_cases i <;> simp [differences]

theorem ker_differences : LinearMap.ker differences = diagonal := by
  ext v
  rw [LinearMap.mem_ker, diagonal, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [differences, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val, Pi.zero_apply]
      at h0 h1
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    ext i; fin_cases i <;> simp [differences]

/-- The claim `m3`. -/
theorem certificate :
    -- a linear expression does not depend on the level exactly when its coefficients have the sum 0
    (∀ a b c : ℝ, (∀ x y z t : ℝ,
      a * (x + t) + b * (y + t) + c * (z + t) = a * x + b * y + c * z) ↔ a + b + c = 0) ∧
    -- `(x, y, z) ↦ (y - x, z - y)` is a linear map onto the plane whose kernel is the line `W`
    ∃ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      (∀ x y z : ℝ, T ![x, y, z] = ![y - x, z - y]) ∧
      Function.Surjective T ∧
      LinearMap.ker T = Submodule.span ℝ {![1, 1, 1]} ∧
      -- so it gives an isomorphism from the quotient by `W` to the plane
      ∃ e : ((Fin 3 → ℝ) ⧸ (Submodule.span ℝ {![1, 1, 1]} : Submodule ℝ (Fin 3 → ℝ))) ≃ₗ[ℝ]
          (Fin 2 → ℝ), ∀ v, e (Submodule.Quotient.mk v) = T v := by
  refine ⟨fun a b c => ⟨fun h => ?_, fun h x y z t => ?_⟩, differences, fun x y z => ?_,
    differences_surjective, ker_differences, ?_⟩
  · simpa using h 0 0 0 1
  · linear_combination t * h
  · simp [differences]
  · exact ⟨(Submodule.quotEquivOfEq _ _ ker_differences.symm).trans
      (differences.quotKerEquivOfSurjective differences_surjective), fun v => rfl⟩

end Arche.Developments.MakeItZero.Claim3
