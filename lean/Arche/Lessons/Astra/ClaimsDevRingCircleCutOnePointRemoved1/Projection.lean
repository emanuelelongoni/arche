import Arche.Lessons.Next.N1Circle.Cut

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Projection

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Cut
noncomputable section

/-- Solve the projection equations off the north pole. -/
lemma coordinates (x y : ℝ) (circle : x^2 + y^2 = 1) (hy : y ≠ 1) :
    let u := x / (1-y)
    1 + u^2 = 2/(1-y) ∧ y = (u^2-1)/(u^2+1) ∧ x = 2*u/(1+u^2) := by
  let u := x / (1-y)
  have nz : 1-y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h : 1 + u^2 = 2/(1-y) := by
    unfold u
    field_simp
    linear_combination circle
  refine ⟨h,?_,?_⟩
  · change y = (u^2-1)/(u^2+1)
    rw [eq_div_iff (by positivity)]
    rw [eq_div_iff nz] at h
    linear_combination -h
  · change x = 2*u/(1+u^2)
    rw [eq_div_iff (by positivity), h]
    unfold u
    ring

/-- Every abscissa on the line is reached by exactly one point of the
punctured circle. -/
lemma unique_point (u : ℝ) :
    ∃! P : ℝ × ℝ, P.1^2 + P.2^2 = 1 ∧ P.2 ≠ 1 ∧ P.1 / (1-P.2) = u := by
  let x := 2*u/(1+u^2)
  let y := (u^2-1)/(u^2+1)
  have ny : y ≠ 1 := by
    unfold y
    rw [ne_eq, div_eq_iff (by positivity)]
    linarith
  refine ⟨(x,y),⟨?_,ny,?_⟩,?_⟩
  · change x^2 + y^2 = 1
    unfold x y
    rw [add_comm 1]
    field_simp
    ring
  · change x / (1-y) = u
    rw [div_eq_iff (sub_ne_zero.mpr ny.symm)]
    unfold x y
    rw [add_comm 1]
    field_simp
    ring
  · rintro ⟨a,b⟩ ⟨hc,hb,hu⟩
    change a / (1-b) = u at hu
    obtain ⟨_,h₂,h₁⟩ := coordinates a b hc hb
    rw [hu] at h₁ h₂
    exact Prod.ext h₁ h₂

/-- The denominator is a unit. Thus every polynomial and exponent
really do define a fraction in the localization. -/
lemma fraction (p : Polynomial ℝ) (k : ℕ) :
    ∃! z : Frac f₀, z * (1+s^2)^k = Polynomial.aeval s p := by
  have cancel : v^k * (1+s^2)^k = 1 := by rw [← mul_pow, mul_comm, s_v, one_pow]
  refine ⟨Polynomial.aeval s p * v^k, by dsimp only; rw [mul_assoc, cancel, mul_one], ?_⟩
  intro z hz
  rw [← hz, mul_assoc, mul_comm ((1+s^2)^k), cancel, mul_one]

/-- Conversely no other elements occur. -/
lemma all_fractions (z : Frac f₀) :
    ∃ (p : Polynomial ℝ) (k : ℕ), z * (1+s^2)^k = Polynomial.aeval s p := by
  obtain ⟨p,k,h⟩ := isFrac z
  exact ⟨p,k,by rw [h, mul_assoc, ← mul_pow, mul_comm v, s_v, one_pow, mul_one]⟩

/-- m4. Real projection, inverse formulas and both directions of the
fraction description in T[1/(1-sin t)]. Here s and v are the actual
localization elements cos t/(1-sin t) and 1/(1+s²). -/
theorem certificate :
    (∀ t : ℝ, Real.sin t ≠ 1 →
      let u := Real.cos t / (1-Real.sin t)
      1 + u^2 = 2/(1-Real.sin t) ∧ Real.sin t = (u^2-1)/(u^2+1) ∧
        Real.cos t = 2*u/(1+u^2)) ∧
    (∀ u : ℝ, ∃! P : ℝ × ℝ, P.1^2 + P.2^2 = 1 ∧ P.2 ≠ 1 ∧ P.1 / (1-P.2) = u) ∧
    s * inc f₀ (1 - sin 1) = inc f₀ (cos 1) ∧
    (1+s^2) * v = 1 ∧
    (∀ z : Frac f₀, ∃ (p : Polynomial ℝ) (k : ℕ), z * (1+s^2)^k = Polynomial.aeval s p) ∧
    ∀ (p : Polynomial ℝ) (k : ℕ), ∃! z : Frac f₀, z * (1+s^2)^k = Polynomial.aeval s p := by
  refine ⟨fun t ht => coordinates _ _ (Real.cos_sq_add_sin_sq t) ht, unique_point, ?_,
    s_v, all_fractions, fraction⟩
  rw [s, map_sub, map_one, mul_assoc, mul_comm r, f_r, mul_one]

end
end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Projection
