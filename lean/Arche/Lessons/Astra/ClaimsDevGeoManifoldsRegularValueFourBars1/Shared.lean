import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared
noncomputable section
def G (a c d t u : ℝ) := (a * Real.cos t - (d + c * Real.cos u))^2 + (a * Real.sin t - c * Real.sin u)^2

/-- Reversing all signs allows us to put the frame alone on the right. -/
def Signed (a b c d : ℝ) : Prop :=
  ∃ i j k : ℝ, (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧ (k = 1 ∨ k = -1) ∧ i*a + j*b + k*c = d

/-- The two angle coordinates are represented by complex units of norm one. -/
def Positions (a b c d : ℝ) : Set (Circle × Circle) :=
  {z | ‖(a : ℂ) * z.1.val - (d + (c : ℂ) * z.2.val)‖ = b}

/-- Squared diagonal and the two signed, scaled triangle heights. -/
def Model (l h r s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1^2 = (p.1-l)*(h-p.1) ∧ p.2.2^2 = (p.1-r)*(s-p.1)}

lemma G_exp (a c d t u : ℝ) :
    ‖(a : ℂ) * (Circle.exp t).val - (d + (c : ℂ) * (Circle.exp u).val)‖^2 =
      G a c d t u := by
  rw [Complex.sq_norm]
  simp [G,Complex.normSq_apply,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,pow_two]
end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared
