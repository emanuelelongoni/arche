import Mathlib
open Real

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Sine
noncomputable section

def solution (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
    x^2 * deriv (deriv u) x + 2*x * deriv u x + x^2 * u x = 0

private lemma solve {g h : ℝ → ℝ} (dg : ∀ x, HasDerivAt g (h x) x)
    (dh : ∀ x, HasDerivAt h (-g x) x) : solution (fun x => g x / x) := by
  intro x hx
  have d (t : ℝ) (ht : 0 < t) := (dg t).div (hasDerivAt_id' t) ht.ne'
  have eq : deriv (fun t => g t / t) =ᶠ[nhds x] (fun t => (h t*t - g t)/t^2) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simpa using! (d t ht).deriv
  have d2 := (((dh x).mul (hasDerivAt_id' x)).sub (dg x)).div
    ((hasDerivAt_id' x).pow 2) (show x^2 ≠ 0 by positivity)
  have d2' := d2.congr_of_eventuallyEq eq
  refine ⟨(d x hx).differentiableAt, d2'.differentiableAt, ?_⟩
  rw [d2'.deriv, eq.eq_of_nhds]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  ring

theorem certificate :
    solution (fun x => sin x/x) ∧ solution (fun x => cos x/x) ∧
    ∀ a b : ℝ, (∀ x : ℝ, 0 < x → a*(sin x/x) + b*(cos x/x) = 0) → a = 0 ∧ b = 0 := by
  refine ⟨solve hasDerivAt_sin hasDerivAt_cos, solve hasDerivAt_cos ?_, ?_⟩
  · intro x
    exact (hasDerivAt_sin x).neg
  · intro a b h
    have hb := h π pi_pos
    have ha := h (π/2) (by positivity)
    simp [pi_ne_zero] at hb ha
    tauto
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Sine
