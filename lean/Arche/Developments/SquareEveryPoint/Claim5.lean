import Arche.Lessons.Next.CxPlane.TwoParts

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.complex.cauchy-riemann.square-every-point`, stated in the
problem "Only right angles".

A map that is linear over the real numbers is a term of `ℂ →ₗ[ℝ] ℂ`. Two arrows `p` and `q` are at a
right angle if the real part of `p · conj q` is `0`; so `0` is at a right angle to every arrow.
-/

namespace Arche.Developments.SquareEveryPoint.Claim5

open Complex ComplexConjugate
open Arche.Lessons.Next.CxPlane.TwoParts (first second decompose)

/-- The arrows `p` and `q` are at a right angle. -/
def Right (p q : ℂ) : Prop := (p * conj q).re = 0

/-- `h` and `ih` are at a right angle. -/
theorem right_turn (h : ℂ) : Right h (I * h) := by
  simp [Right]
  ring

/-- The page's calculation: with `A(h) = ah + b·conj h` the real part of `A(h) · conj A(ih)` is `-2`
times the imaginary part of `a · conj b · h²`. -/
theorem product (a b h : ℂ) :
    ((a * h + b * conj h) * conj (a * (I * h) + b * conj (I * h))).re =
      -2 * (a * conj b * h ^ 2).im := by
  simp [pow_two]
  ring

/-- The claim `m5`. -/
theorem certificate :
    (∀ A : ℂ →ₗ[ℝ] ℂ, (∀ p q : ℂ, (p * conj q).re = 0 → (A p * conj (A q)).re = 0) →
      (∃ a : ℂ, ∀ h, A h = a * h) ∨ ∃ b : ℂ, ∀ h, A h = b * conj h) ∧
    -- `ah` keeps the ratio of any two arrows that are not `0`
    (∀ a : ℂ, a ≠ 0 → ∀ p q : ℂ, p ≠ 0 → q ≠ 0 →
      a * p ≠ 0 ∧ a * q ≠ 0 ∧ a * q / (a * p) = q / p) ∧
    -- `b · conj h` turns it into its conjugate
    ∀ b : ℂ, b ≠ 0 → ∀ p q : ℂ, p ≠ 0 → q ≠ 0 →
      b * conj p ≠ 0 ∧ b * conj q ≠ 0 ∧ b * conj q / (b * conj p) = conj (q / p) := by
  refine ⟨fun A hA => ?_, fun a ha p q hp hq => ⟨mul_ne_zero ha hp, mul_ne_zero ha hq,
    mul_div_mul_left q p ha⟩, fun b hb p q hp hq => ⟨mul_ne_zero hb ((map_ne_zero _).2 hp),
    mul_ne_zero hb ((map_ne_zero _).2 hq), ?_⟩⟩
  · have key : ∀ h : ℂ, (first A * conj (second A) * h ^ 2).im = 0 := by
      intro h
      have e := hA h (I * h) (right_turn h)
      rw [decompose A h, decompose A (I * h), product] at e
      linarith
    -- the directions `1` and `1 + i`; the square of `1 + i` is `2i`
    have k₁ := key 1
    have k₂ := key (1 + I)
    rw [one_pow, mul_one] at k₁
    rw [show (1 + I : ℂ) ^ 2 = ((2 : ℝ) : ℂ) * I by push_cast; linear_combination I_sq,
      ← mul_assoc, mul_right_comm, im_mul_ofReal, mul_I_im] at k₂
    have z : first A * conj (second A) = 0 := Complex.ext (by simpa using k₂) k₁
    rcases mul_eq_zero.1 z with h | h
    · exact Or.inr ⟨second A, fun w => by rw [decompose A w, h, zero_mul, zero_add]⟩
    · refine Or.inl ⟨first A, fun w => ?_⟩
      rw [decompose A w, (map_eq_zero _).1 h, zero_mul, add_zero]
  · rw [mul_div_mul_left _ _ hb, map_div₀]

end Arche.Developments.SquareEveryPoint.Claim5
