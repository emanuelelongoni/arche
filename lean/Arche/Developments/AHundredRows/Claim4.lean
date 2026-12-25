import Arche.Lessons.Next.N1Cancel.SameKernels
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.AHundredRows.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.rectangular.a-hundred-rows`, stated in the
section "Where did we need the one?".

`D` and `J` are the derivative and the integral from `0` in the ring of the linear maps of the real
polynomials to themselves. In a product the map on the right acts first. `row K` is `(1, 0)` and
`col K` is the column with the entries `1, 0`.
-/

open Matrix Polynomial Arche.Lessons.Next.N1Cancel.OneSided Arche.Lessons.Next.N1Cancel.SameKernels

/-- The claim `m4`. -/
theorem certificate :
    -- `D` is the derivative and `J` the integral from `0`
    ((∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧
      (∀ (f : ℝ[X]) (x : ℝ), (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t)) ∧
    -- `DJ = 1` is a unit, and `JD` sends the constant `1` to `0` and is not a unit
    (D * J = 1 ∧ IsUnit (D * J) ∧ (J * D) 1 = 0 ∧ ¬ IsUnit (J * D)) ∧
    -- the row and the column, over any field
    (∀ (K : Type*) [Field K], row K = !![1, 0] ∧ col K = !![1; 0] ∧ row K * col K = 1 ∧
      (col K * row K) *ᵥ ![0, 1] = 0 ∧ ¬ IsUnit (col K * row K)) ∧
    -- what `a` kills, `1 - ba` keeps and `ba` kills: in a ring, and for linear maps between
    -- two spaces
    (∀ (R : Type*) [Ring R] (a b x : R), a * x = 0 → (1 - b * a) * x = x ∧ b * a * x = 0) ∧
    (∀ (R V W : Type*) [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
      (a : V →ₗ[R] W) (b : W →ₗ[R] V) (x : V), a x = 0 →
      (1 - b ∘ₗ a : Module.End R V) x = x ∧ (b ∘ₗ a) x = 0) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := falseProductUnits.1
  refine ⟨⟨calculus.1, J_eval⟩, ⟨h1, h2, h3, h5⟩, fun K _ => ?_, fun R _ a b x h => ?_,
    fun R V W _ _ _ _ _ a b x h => ?_⟩
  · have h0 : (col K * row K) *ᵥ ![0, 1] = 0 := by
      rw [col_mul_row]
      ext i
      fin_cases i <;> simp [mulVec, dotProduct]
    refine ⟨rfl, rfl, row_mul_col K, h0, fun hu => ?_⟩
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    have h : (![0, 1] : Fin 2 → K) = 0 := by
      rw [← one_mulVec (![0, 1] : Fin 2 → K), ← hw, ← mulVec_mulVec, h0, mulVec_zero]
    exact one_ne_zero (congrFun h 1)
  · have h0 : b * a * x = 0 := by rw [mul_assoc, h, mul_zero]
    exact ⟨by rw [sub_mul, one_mul, h0, sub_zero], h0⟩
  · have h0 : (b ∘ₗ a) x = 0 := by rw [LinearMap.comp_apply, h, map_zero]
    exact ⟨by rw [LinearMap.sub_apply, h0, sub_zero]; rfl, h0⟩

end Arche.Developments.AHundredRows.Claim4
