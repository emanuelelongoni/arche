import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Polygon

abbrev Form := MvPolynomial (Fin 2) ℂ

/-- At a pole of the third orbit the two other forms have degree n and
character −1. The form of degree 2 on this orbit has character 1. -/
noncomputable def character (n : ℕ) (r : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I) / n * r)

private theorem restriction (n a b c : ℕ) (hn : 2 ≤ n)
    (F₁ F₂ F₃ : Form) (σ : Form →ₐ[ℂ] Form)
    (ha : σ F₁ = character n n • F₁) (hb : σ F₂ = character n n • F₂)
    (hc : σ F₃ = character n (2 - 2) • F₃)
    (nz : F₁ ^ a * F₂ ^ b * F₃ ^ c ≠ 0)
    (inv : σ (F₁ ^ a * F₂ ^ b * F₃ ^ c) = F₁ ^ a * F₂ ^ b * F₃ ^ c) :
    a + b ≠ 1 := by
  have neg : character n n = -1 := by
    unfold character
    rw [div_mul_cancel₀ _ (by positivity), Complex.exp_neg_pi_mul_I]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, ha, hb, hc, neg] at inv
  intro sum
  have cases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [character, sub_self, mul_zero, Complex.exp_zero, one_smul, neg_one_smul,
      pow_one, pow_zero, one_mul, mul_one, neg_mul] at inv nz <;> exact nz (neg_eq_self.mp inv)

/-- The order on the first line of an arm whose pole has multiplicity e. -/
noncomputable def first (d : ℝ) (e m : ℕ) : ℝ := e + (d - 2 * e) / (2 * m)

/-- r contacts counted with multiplicity, all on lines of order u. -/
def pattern (a b c : ℕ) (A B C : ℝ) (r : ℕ) (u : ℝ) : Prop :=
  a + b + c = r ∧ (a ≠ 0 → A = u) ∧ (b ≠ 0 → B = u) ∧ (c ≠ 0 → C = u)

private theorem total {a b c r : ℕ} {A B C u : ℝ} (h : pattern a b c A B C r u) :
    a * A + b * B + c * C = r * u := by
  have term (m : ℕ) (v : ℝ) (e : m ≠ 0 → v = u) : m * v = m * u := by
    by_cases hz : m = 0
    · simp [hz]
    · rw [e hz]
  rw [term a A h.2.1, term b B h.2.2.1, term c C h.2.2.2, ← h.1]
  push_cast
  ring

/-- m5. It suffices to test invariance under the generator at one pole of
the third orbit, with the character values from geo.quotient-surfaces.orbit-forms.
The degree and three end orders are those of the (2,2,n) arms. -/
theorem certificate (n a b c : ℕ) (hn : 2 ≤ n)
    (F₁ F₂ F₃ : Form) (σ : Form →ₐ[ℂ] Form)
    (ha : σ F₁ = character n n • F₁) (hb : σ F₂ = character n n • F₂)
    (hc : σ F₃ = character n (2 - 2) • F₃)
    (nz : F₁ ^ a * F₂ ^ b * F₃ ^ c ≠ 0)
    (inv : σ (F₁ ^ a * F₂ ^ b * F₃ ^ c) = F₁ ^ a * F₂ ^ b * F₃ ^ c) :
    let d : ℝ := (n : ℝ) * a + (n : ℝ) * b + 2 * c
    let A := first d a 2
    let B := first d b 2
    let C := first d c n
    a * A + b * B + c * C ≠ 2 ∧
      ¬ pattern a b c A B C 1 2 ∧ ¬ pattern a b c A B C 2 1 := by
  intro d A B C
  have excluded := restriction n a b c hn F₁ F₂ F₃ σ ha hb hc nz inv
  have expand : a * A + b * B + c * C =
      ((a : ℝ)^2 + (b : ℝ)^2) / 2 + n * ((a : ℝ) + b)^2 / 4 +
      c * ((a : ℝ) + b) + (c : ℝ)^2 := by
    dsimp [A, B, C, first, d]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have bad : a * A + b * B + c * C ≠ 2 := by
    rw [expand]
    rcases (show (a = 0 ∧ b = 0) ∨ 2 ≤ a + b by omega) with ⟨rfl,rfl⟩ | both
    · simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero,
        zero_div]
      exact_mod_cast (show c ^ 2 ≠ 2 by
        rcases (show c ≤ 1 ∨ 2 ≤ c by omega) with h | h <;> nlinarith)
    · have hsum : (2 : ℝ) ≤ a + (b : ℝ) := by exact_mod_cast both
      have hsq : (4 : ℝ) ≤ ((a : ℝ) + b)^2 := by nlinarith
      have big := mul_le_mul (show (2 : ℝ) ≤ n by exact_mod_cast hn) hsq
        (by norm_num) (by positivity)
      have cross : 0 ≤ (c : ℝ) * ((a : ℝ) + b) := by positivity
      nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg (c : ℝ)]
  exact ⟨bad, fun h => bad (by simpa using total h), fun h => bad (by simpa using total h)⟩

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Polygon
