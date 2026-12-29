import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople3.Rounds

noncomputable def step (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := (e - b*p.2)/a
  (x, (f - c*x)/d)

noncomputable def exchanged (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := (e - a*p.1)/b
  ((f - d*y)/c, y)

private lemma after_first (a b c d e f : ℝ) (ha : a ≠ 0) (hd : d ≠ 0)
    (z : ℝ × ℝ) (h₁ : a*z.1+b*z.2=e) (h₂ : c*z.1+d*z.2=f)
    (p : ℝ × ℝ) :
    step a b c d e f (step a b c d e f p) - z =
      (c*b/(a*d)) • (step a b c d e f p - z) := by
  subst e f
  ext <;> simp [step] <;> field_simp <;> ring

theorem certificate (a b c d e f : ℝ) (det : a*d-c*b ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0) :
    let q := c*b/(a*d)
    ∃ z : ℝ × ℝ, (a*z.1+b*z.2=e ∧ c*z.1+d*z.2=f) ∧
      (∀ w : ℝ × ℝ, a*w.1+b*w.2=e → c*w.1+d*w.2=f → w = z) ∧
      (∀ p : ℝ × ℝ, step a b c d e f (step a b c d e f p) - z =
        q • (step a b c d e f p - z)) ∧
      (q ≠ 0 → ∀ p : ℝ × ℝ, exchanged a b c d e f (exchanged a b c d e f p) - z =
        (1/q) • (exchanged a b c d e f p - z)) := by
  let z : ℝ × ℝ := ((d*e-b*f)/(a*d-c*b), (a*f-c*e)/(a*d-c*b))
  have h₁ : a*z.1+b*z.2=e := by simp only [z, ← mul_div_assoc, ← add_div, div_eq_iff det]; ring
  have h₂ : c*z.1+d*z.2=f := by simp only [z, ← mul_div_assoc, ← add_div, div_eq_iff det]; ring
  refine ⟨z, ⟨h₁,h₂⟩, ?_, after_first a b c d e f ha hd z h₁ h₂, ?_⟩
  · intro w h k
    ext <;> apply mul_left_cancel₀ det
    · linear_combination d*h - b*k - d*h₁ + b*h₂
    · linear_combination a*k - c*h - a*h₂ + c*h₁
  · intro hq p
    have hc : c ≠ 0 := fun h => hq (by simp [h])
    have hb : b ≠ 0 := fun h => hq (by simp [h])
    have h := after_first b a d c e f hb hc z.swap
      (by simpa [add_comm] using h₁) (by simpa [add_comm] using h₂) p.swap
    rw [show 1/(c*b/(a*d)) = d*a/(b*c) by field_simp]
    exact congrArg Prod.swap h

end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople3.Rounds
