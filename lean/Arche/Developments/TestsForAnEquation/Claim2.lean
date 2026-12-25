import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false

namespace Arche.Developments.TestsForAnEquation.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.spectral.adjoint.tests-for-an-equation`, stated in the
sections "Every measurement is a vector", "To the other side" and "The tests".
-/

open Real intervalIntegral

/-- The space of the real functions `a + b cos x + c sin x`. -/
def Trig : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ a b c : ℝ, f = fun x => a + b * cos x + c * sin x}
  zero_mem' := ⟨0, 0, 0, by funext x; simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by funext x; simp only [Pi.add_apply]; ring⟩
  smul_mem' := by
    rintro r _ ⟨a, b, c, rfl⟩
    exact ⟨r * a, r * b, r * c, by funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- The derivative of `a + b cos x + c sin x` at each place. -/
theorem hasDerivAt_trig (a b c x : ℝ) :
    HasDerivAt (fun x => a + b * cos x + c * sin x) (0 + c * cos x + -b * sin x) x := by
  have h := (((hasDerivAt_cos x).const_mul b).const_add a).add ((hasDerivAt_sin x).const_mul c)
  exact h.congr_deriv (by ring)

theorem deriv_trig (a b c : ℝ) :
    deriv (fun x => a + b * cos x + c * sin x) = fun x => 0 + c * cos x + -b * sin x :=
  funext fun x => (hasDerivAt_trig a b c x).deriv

/-- The integral of `a + b cos x + c sin x` from `0` to `2 π`. -/
theorem integral_trig (a b c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), (a + b * cos x + c * sin x) = 2 * π * a := by
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The claim `m2`. -/
theorem certificate :
    -- the value of `a + b x` at `1` is an integral
    (∀ a b : ℝ, a + b * 1 = ∫ x in (-1 : ℝ)..1, (a + b * x) * (1 / 2 + 3 / 2 * x)) ∧
    -- the derivative maps the space of the `a + b cos x + c sin x` into itself
    (∀ f ∈ Trig, (∀ x, DifferentiableAt ℝ f x) ∧ deriv f ∈ Trig) ∧
    -- `⟨D f, g⟩ = - ⟨f, D g⟩`
    (∀ f ∈ Trig, ∀ g ∈ Trig, ∫ x in (0 : ℝ)..(2 * π), deriv f x * g x =
      -∫ x in (0 : ℝ)..(2 * π), f x * deriv g x) ∧
    -- `b` is some `D f` if and only if its integral is `0`
    (∀ b ∈ Trig, (∃ f ∈ Trig, deriv f = b) ↔ ∫ x in (0 : ℝ)..(2 * π), b x = 0) := by
  refine ⟨fun a b => ?_, ?_, ?_, ?_⟩
  · have h : ∀ x : ℝ, (a + b * x) * (1 / 2 + 3 / 2 * x) =
        a / 2 + (3 / 2 * a + b / 2) * x ^ 1 + 3 / 2 * b * x ^ 2 := fun x => by ring
    simp only [h]
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [integral_const, integral_const_mul, integral_pow, smul_eq_mul]
    norm_num
    ring
  · rintro _ ⟨a, b, c, rfl⟩
    exact ⟨fun x => (hasDerivAt_trig a b c x).differentiableAt, 0, c, -b, deriv_trig a b c⟩
  · rintro _ ⟨a, b, c, rfl⟩ _ ⟨a', b', c', rfl⟩
    rw [deriv_trig, deriv_trig]
    have h := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
      (fun x _ => hasDerivAt_trig a b c x) (fun x _ => hasDerivAt_trig a' b' c' x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h]
    simp
  · rintro _ ⟨a, b, c, rfl⟩
    rw [integral_trig]
    constructor
    · rintro ⟨_, ⟨a', b', c', rfl⟩, h⟩
      rw [deriv_trig] at h
      have h1 := integral_trig 0 c' (-b')
      rw [h, integral_trig] at h1
      rw [h1, mul_zero]
    · intro h
      have ha : a = 0 := (mul_eq_zero.1 h).resolve_left (by positivity)
      exact ⟨_, ⟨0, -c, b, rfl⟩, by rw [deriv_trig, ha, neg_neg]⟩

end Arche.Developments.TestsForAnEquation.Claim2
