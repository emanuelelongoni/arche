import Mathlib

open Polynomial Set

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Algebra

theorem fourth_powers (a b x y z : ℂ)
    (h : (X - C x) * (X - C y) * (X - C z) = X^3 - C a * X^2 + C b * X - 2) :
    x^4 + y^4 + z^4 = (a^2-2*b)^2-2*(b^2-4*a) ∧
      (a^2-2*b)^2-2*(b^2-4*a) = 2*(b-a^2)^2-a^4+8*a := by
  have he : (X - C x) * (X - C y) * (X - C z) =
      X^3 - C (x+y+z)*X^2 + C (x*y+x*z+y*z)*X - C (x*y*z) := by
    simp only [map_add, map_mul]
    ring
  rw [he] at h
  have h₂ := congrArg (fun p : ℂ[X] => p.coeff 2) h
  have h₁ := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h₀ := congrArg (fun p : ℂ[X] => p.coeff 0) h
  have castTwo : (2 : ℂ[X]) = C (2 : ℂ) := (Polynomial.C_ofNat 2).symm
  have ha : x+y+z = a := by
    simp only [castTwo, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h₂
    norm_num at h₂
    linear_combination -h₂
  have hb : x*y+x*z+y*z = b := by
    simp only [castTwo, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h₁
    simpa using h₁
  have hc : x*y*z = 2 := by
    simp only [castTwo, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h₀
    simpa using h₀
  refine ⟨?_, by ring⟩
  have step : x^4+y^4+z^4 =
    ((x+y+z)^2-2*(x*y+x*z+y*z))^2 -
      2*((x*y+x*z+y*z)^2-2*(x+y+z)*(x*y*z)) := by ring
  rwa [ha, hb, hc, show ∀ a : ℂ, 2*a*2 = 4*a from fun a => by ring] at step

theorem principal (A : Subring ℂ) (J : Ideal A) (_hne : J ≠ ⊥) (α : ℂ)
    (h : (fun a : A => (a : ℂ)) '' (J : Set A) =
      (fun a : A => α * (a : ℂ)) '' (univ : Set A)) :
    α ∈ A ∧ ∃ a : A, (a : ℂ) = α ∧ J = Ideal.span {a} := by
  have ha : α ∈ (fun a : A => (a : ℂ)) '' (J : Set A) := by
    rw [h]
    exact ⟨1, mem_univ _, by simp⟩
  obtain ⟨a, haJ, ha⟩ := ha
  refine ⟨ha ▸ a.property, a, ha, le_antisymm ?_ (Ideal.span_le.mpr ?_)⟩
  · intro j hj
    have hj' : (j : ℂ) ∈ (fun x : A => α * (x : ℂ)) '' (univ : Set A) := by
      rw [← h]
      exact ⟨j, hj, rfl⟩
    obtain ⟨u, _, hu⟩ := hj'
    rw [Ideal.mem_span_singleton]
    exact ⟨u, Subtype.ext (by simpa only [Subring.coe_mul, ha] using hu.symm)⟩
  · simpa only [singleton_subset_iff] using haJ

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Algebra
