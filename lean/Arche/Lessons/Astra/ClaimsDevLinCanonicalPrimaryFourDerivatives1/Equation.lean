import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Equation
open Real Polynomial

def family (n : ℕ) (l : ℝ) : degreeLT ℝ n →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := exp (l*x) * p.val.eval x
  map_add' p q := by ext x; simp [mul_add]
  map_smul' c p := by ext x; simp; ring

lemma dimension (n : ℕ) (l : ℝ) :
    Module.finrank ℝ (LinearMap.range (family n l)) = n := by
  have inj : Function.Injective (family n l) := by
    intro p q eq
    apply Subtype.ext
    apply Polynomial.funext
    intro x
    exact mul_left_cancel₀ (exp_ne_zero (l*x)) (congrFun eq x)
  rw [LinearMap.finrank_range_of_inj inj, (degreeLTEquiv ℝ n).finrank_eq]
  simp

def IVP (y : ℝ → ℝ) : Prop :=
  Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
  (∀ x, deriv (deriv y) x = 2 * deriv y x - y x) ∧ y 0 = 0 ∧ deriv y 0 = 1

lemma formula (a b x : ℝ) : HasDerivAt (fun t => exp t * (a + b*t))
    (exp x * (a+b + b*x)) x := by
  exact ((Real.hasDerivAt_exp x).mul
    (((hasDerivAt_id' x).const_mul b).const_add a)).congr_deriv (by ring)

lemma example_mem : IVP (fun x => x * exp x) := by
  have e : (fun x => x * exp x) = fun t => exp t * (0 + 1*t) := by ext; ring
  have d (a b : ℝ) : deriv (fun t => exp t * (a + b*t)) =
      fun x => exp x * (a+b + b*x) := funext fun x => (formula a b x).deriv
  rw [e, IVP, d, d]
  exact ⟨fun x => (formula _ _ x).differentiableAt, fun x => (formula _ _ x).differentiableAt,
    fun x => by ring, by simp, by simp⟩

