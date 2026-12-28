import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The two parametrisations of the first quintic, including the converse. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Cosine

open Complex

lemma laurent {y : ℂ} (hy : y ≠ 0) :
    (y + 1/y)^5 - 5*(y + 1/y)^3 + 5*(y + 1/y) = y^5 + 1/y^5 := by
  field_simp
  ring

lemma lift (x : ℂ) : ∃ y : ℂ, y ≠ 0 ∧ x = y + 1/y := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (x^2 - 4) (by decide : 0 < 2)
  let y := (x + d)/2
  have h : (x - y)*y = 1 := by unfold y; linear_combination -hd / 4
  have hy : y ≠ 0 := fun h0 => zero_ne_one (by simpa only [h0, mul_zero] using h)
  exact ⟨y, hy, by rw [← (eq_div_iff hy).2 h]; ring⟩

lemma roots {t y : ℂ} (hy : y ≠ 0) :
    (y + 1/y)^5 - 5*(y + 1/y)^3 + 5*(y + 1/y) + t = 0 ↔
      y^10 + t*y^5 + 1 = 0 := by
  rw [laurent hy, ← mul_left_inj' (pow_ne_zero 5 hy), zero_mul,
    show (y^5 + 1/y^5 + t)*y^5 = y^10 + t*y^5 + 1 by field_simp; ring]

lemma five (θ : ℂ) :
    (2*cos θ)^5 - 5*(2*cos θ)^3 + 5*(2*cos θ) = 2*cos (5*θ) := by
  have e (w : ℂ) : 2*cos w = exp (w*I) + 1/exp (w*I) := by
    rw [two_cos, neg_mul, exp_neg, one_div]
  rw [e, laurent (exp_ne_zero _), e, mul_assoc, exp_ofNat_mul]

/-- At every complex parameter the substitution gives exactly the full set of roots.
This includes the two critical parameters. -/
theorem parametrisations :
    (∀ θ : ℂ, (2*cos θ)^5 - 5*(2*cos θ)^3 + 5*(2*cos θ) = 2*cos (5*θ)) ∧
    (∀ t θ : ℂ, cos (5*θ) = -t/2 →
      (2*cos θ)^5 - 5*(2*cos θ)^3 + 5*(2*cos θ) + t = 0) ∧
    (∀ t y : ℂ, y ≠ 0 → y^10 + t*y^5 + 1 = 0 →
      (y + 1/y)^5 - 5*(y + 1/y)^3 + 5*(y + 1/y) + t = 0) ∧
    ∀ t x : ℂ, x^5 - 5*x^3 + 5*x + t = 0 →
      ∃ y : ℂ, y ≠ 0 ∧ y^10 + t*y^5 + 1 = 0 ∧ x = y + 1/y := by
  refine ⟨five, fun t θ h => ?_, fun _ _ hy => (roots hy).2, fun t x hx => ?_⟩
  · rw [five, h]; ring
  · obtain ⟨y, hy, rfl⟩ := lift x
    exact ⟨y, hy, (roots hy).1 hx, rfl⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Cosine
