import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! Algebra of the cubic and quartic resolvents in *Five roots*. -/

namespace Arche.Lessons.Astra.TreatisesNew.Roots

/-- The two Fourier sums for a depressed cubic. Their half-difference of cubes
is a choice of the square root in Cardano's formula. -/
theorem cardanoData (a b c ω : ℂ) (hs : a + b + c = 0) (hω : 1 + ω + ω^2 = 0) :
    let p := a*b + a*c + b*c
    let q := -(a*b*c)
    let u := a + ω*b + ω^2*c
    let v := a + ω^2*b + ω*c
    u*v = -3*p ∧ u^3 + v^3 = -27*q ∧ (u + v)/3 = a ∧
      ((u^3 - v^3)/2)^2 = 729/4*q^2 + 27*p^3 ∧
      u^3 = -27/2*q + (u^3 - v^3)/2 := by
  intro p q u v
  have hsum : u + v = 3*a := by
    unfold u v
    linear_combination (b+c)*hω - hs
  have hprod : u*v = -3*p := by
    unfold u v p
    linear_combination
      (a*b + a*c + (b^2+c^2)*(ω-1) + b*c*(ω^2-ω+1))*hω + (a+b+c)*hs
  have ha : a^3 + p*a + q = 0 := by
    unfold p q
    linear_combination a^2*hs
  have hc : u^3 + v^3 = -27*q := by
    calc
      _ = (u+v)^3 - 3*(u*v)*(u+v) := by ring
      _ = -27*q := by rw [hsum, hprod]; linear_combination 27*ha
  refine ⟨hprod, hc, by rw [hsum]; ring, ?_, ?_⟩
  · calc
      _ = (u^3 + v^3)^2/4 - (u*v)^3 := by ring
      _ = _ := by rw [hc, hprod]; ring
  · linear_combination hc / 2

/-- For either square-root choice with nonzero cube root, all three choices
of cube root give a factorization, including multiplicities. -/
theorem cardano (p q d u ω x : ℂ) (hω : 1 + ω + ω^2 = 0)
    (hd : d^2 = 729/4*q^2 + 27*p^3) (hu : u^3 = -27/2*q + d) (hne : u ≠ 0) :
    let v := -3*p/u
    x^3 + p*x + q =
      (x - (u+v)/3) * (x - (ω*u+ω^2*v)/3) * (x - (ω^2*u+ω*v)/3) := by
  intro v
  have hp : u*v = -3*p := by unfold v; field_simp
  have hv : v^3 = -27/2*q - d := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hne)
    rw [← mul_pow, hp, hu]
    linear_combination hd
  calc
    _ = (27*x^3 - 9*(u*v)*x - (u^3+v^3))/27 := by rw [hp, hu, hv]; ring
    _ = _ := by
      linear_combination
        ((3*x-u-v)*((u^2+v^2)*(1-ω) - u*v*(ω^2-ω+1) + 3*(u+v)*x)/27)*hω

/-- If both radicands for the cube root vanish, the cubic is x³. -/
theorem cardanoZero (p q d : ℂ) (hd : d^2 = 729/4*q^2 + 27*p^3)
    (h₁ : -27/2*q + d = 0) (h₂ : -27/2*q - d = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by linear_combination -(h₁ + h₂) / 27
  have hz : d = 0 := by linear_combination (h₁ - h₂) / 2
  have hp : p^3 = 0 := by rw [hz, hq] at hd; linear_combination -hd / 27
  exact ⟨eq_zero_of_pow_eq_zero hp, hq⟩

/-- Factor the resolvent into the three pairings. Recover the first root
from the three signed differences, with their squares and product specified. -/
theorem quartic (a b c d t : ℂ) :
    let s₁ := a+b+c+d
    let s₂ := a*b+a*c+a*d+b*c+b*d+c*d
    let s₃ := a*b*c+a*b*d+a*c*d+b*c*d
    let s₄ := a*b*c*d
    let t₁ := a*b+c*d
    let t₂ := a*c+b*d
    let t₃ := a*d+b*c
    let w₁ := a+b-c-d
    let w₂ := a-b+c-d
    let w₃ := a-b-c+d
    t^3-s₂*t^2+(s₁*s₃-4*s₄)*t-(s₃^2+s₁^2*s₄-4*s₂*s₄) =
        (t-t₁)*(t-t₂)*(t-t₃) ∧
      w₁^2 = s₁^2-4*s₂+4*t₁ ∧ w₂^2 = s₁^2-4*s₂+4*t₂ ∧ w₃^2 = s₁^2-4*s₂+4*t₃ ∧
      w₁*w₂*w₃ = s₁^3-4*s₁*s₂+8*s₃ ∧ (s₁+w₁+w₂+w₃)/4 = a := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Arche.Lessons.Astra.TreatisesNew.Roots
