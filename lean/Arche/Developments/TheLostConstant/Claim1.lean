import Arche.Lessons.Next.N1Cancel.OneSided

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the opening and in the section "What is lost".

`D` and `J` are the derivative and the integral from `0` in the ring of the linear maps of the real
polynomials to themselves, from the certificate of `ring.cancel.eg-calculus`. In a product the map
on the right acts first.
-/

open Polynomial Nat Arche.Lessons.Next.N1Cancel.OneSided

/-- The rung with the number `k` of the ladder: `x ^ k / k!`. -/
noncomputable def rung (k : ℕ) : ℝ[X] := (1 / (k ! : ℝ)) • X ^ k

/-- Integrating goes up one rung. -/
theorem J_rung (k : ℕ) : J (rung k) = rung (k + 1) := by
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [rung, rung, map_smul, J_pow, smul_smul, factorial_succ]
  congr 1
  push_cast
  field_simp

/-- Differentiating goes down one rung. -/
theorem D_rung (k : ℕ) : D (rung (k + 1)) = rung k := by
  rw [← J_rung, ← mul_apply_eq_comp, D_mul_J, one_apply_eq_self]

/-- The claim `m1`. -/
theorem certificate :
    -- `D` is the derivative and `J` the integral from `0`
    (∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧
    (∀ (f : ℝ[X]) (x : ℝ), (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t) ∧
    -- one product is `1` and the other is not
    D * J = 1 ∧ J * D ≠ 1 ∧
    -- `1 - J D` sends `f` to the constant `f(0)`
    (∀ f : ℝ[X], (1 - J * D : Maps) f = C (f.eval 0)) ∧
    -- the ladder: `D` goes down, `1` falls to `0`, and `J` goes up
    (∀ k : ℕ, D ((1 / ((k + 1)! : ℝ)) • X ^ (k + 1)) = (1 / (k ! : ℝ)) • X ^ k) ∧
    D 1 = 0 ∧
    (∀ k : ℕ, J ((1 / (k ! : ℝ)) • X ^ k) = (1 / ((k + 1)! : ℝ)) • X ^ (k + 1)) ∧
    -- `1 - J D` keeps the lowest rung and sends all others to `0`
    (1 - J * D : Maps) 1 = 1 ∧
    (∀ k : ℕ, (1 - J * D : Maps) ((1 / ((k + 1)! : ℝ)) • X ^ (k + 1)) = 0) := by
  refine ⟨calculus.1, J_eval, D_mul_J, J_mul_D_ne_one, defect_apply, D_rung, ?_, J_rung, ?_,
    fun k => ?_⟩
  · exact derivative_one
  · rw [defect_apply, eval_one, map_one]
  · rw [defect_apply]
    simp

end Arche.Developments.TheLostConstant.Claim1
