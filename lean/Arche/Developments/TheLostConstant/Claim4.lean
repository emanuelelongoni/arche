import Arche.Lessons.Next.N1Cancel.OneSided

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the section "One too many".

`D` and `J` are the derivative and the integral from `0` in the ring of the linear maps of the real
polynomials to themselves, from the certificate of `ring.cancel.eg-calculus`.
-/

open Polynomial Arche.Lessons.Next.N1Cancel.OneSided

/-- The claim `m4`. -/
theorem certificate :
    -- `D` is the derivative and `J` the integral from `0`
    (∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧
    (∀ (f : ℝ[X]) (x : ℝ), (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t) ∧
    -- all right inverses of `D`
    (∀ E : Maps, D * E = 1 ↔ ∃ l : ℝ[X] →ₗ[ℝ] ℝ, ∀ f : ℝ[X], E f = J f + C (l f)) ∧
    -- the rule that takes the `n`-th derivative at `0` for the constant
    (∀ (n : ℕ) (f : ℝ[X]),
      (J + (1 - J * D) * D ^ n) f = J f + C ((derivative^[n] f).eval 0)) ∧
    -- integrating from `1` is one of the right inverses
    (∃ E : Maps, D * E = 1 ∧ ∀ (f : ℝ[X]) (x : ℝ), (E f).eval x = ∫ t in (1 : ℝ)..x, f.eval t) := by
  have all : ∀ E : Maps, D * E = 1 ↔
      ∃ l : ℝ[X] →ₗ[ℝ] ℝ, ∀ f : ℝ[X], E f = J f + C (l f) := fun E => by
    rw [all_right_inverses]
    refine exists_congr fun l => forall_congr' fun f => ⟨fun h => Polynomial.funext fun x => ?_,
      fun h x => ?_⟩
    · rw [h, eval_add, eval_C, J_eval]
    · rw [h, eval_add, eval_C, J_eval]
  refine ⟨calculus.1, J_eval, all, fun n f => ?_, J - monomial 0 ∘ₗ leval 1 ∘ₗ J,
    (all _).2 ⟨-(leval 1 ∘ₗ J), fun f => ?_⟩, fun f x => ?_⟩
  · rw [LinearMap.add_apply, defect_mul_apply, D_pow_apply]
  · rw [LinearMap.neg_apply, map_neg, ← sub_eq_add_neg]
    rfl
  · have h : (J - monomial 0 ∘ₗ leval 1 ∘ₗ J : Maps) f = J f - C ((J f).eval 1) := rfl
    rw [h, eval_sub, eval_C, J_eval, J_eval]
    exact intervalIntegral.integral_interval_sub_left (f.continuous.intervalIntegrable _ _)
      (f.continuous.intervalIntegrable _ _)

end Arche.Developments.TheLostConstant.Claim4
