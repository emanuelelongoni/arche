import Arche.Lessons.QuadraticForms.Exercises

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.Opening

open Arche.Lessons.QuadraticForms Arche.Lessons.QuadraticForms.Shared
open Arche.Lessons.Padic.Squares

def HasPoint (K : Type) [Field K] : Prop :=
  ∃ x y z w : K, (x,y,z,w) ≠ (0,0,0,0) ∧ x^2+y^2 = 3*z^2+21*w^2

private theorem atThree (x y z w : ℚ_[3]) (h : x^2+y^2 = 3*z^2+21*w^2) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have sq7 : IsSquare (7 : ℚ_[3]) := by
    have := Exercises.squareAt ⟨3, Nat.prime_three⟩ (by decide) (n := 7) (s := 1)
      (by norm_num) (by norm_num)
    simpa using this
  obtain ⟨r, hr⟩ := sq7.exists_sq
  have rn : r ≠ 0 := by rintro rfl; norm_num at hr
  have ns : ¬ IsSquare (((-1 : ℤ) : ZMod 3)) := by
    rintro ⟨a, ha⟩
    exact (by decide : ∀ t : ZMod 3, ((-1 : ℤ) : ZMod 3) ≠ t*t) a ha
  have ans := Exercises.oddPrime ns x y z (r*w) (by
    push_cast
    rw [mul_pow, ← hr]
    linear_combination h)
  simpa [rn] using ans

private theorem atTwo : HasPoint ℚ_[2] := by
  have hu : IsUnit (33 : ℤ_[2]) := (unitRed _).mpr (by rw [map_ofNat]; decide)
  have sq33 : IsSquare (33 : ℚ_[2]) := by
    have := (integralSquare _ hu).mpr ((two _ hu).mpr ⟨4, by norm_num⟩)
    rw [← Nat.cast_ofNat (R := ℤ_[2]) (n := 33)] at this
    push_cast at this
    exact this
  obtain ⟨r, hr⟩ := sq33.exists_sq
  exact ⟨r,0,2,1,by simp,by rw [← hr]; norm_num⟩

private theorem other (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    HasPoint ℚ_[p] := by
  have unit : ‖(((3 : ℚ) : ℚ_[p]))‖ = 1 := by
    rw [Rat.cast_ofNat, ← Nat.cast_ofNat (R := ℚ_[p]) (n := 3), Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr fun d => h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d)
  have hh : hilb (3 : ℚ_[p]) 3 = 1 := by
    have := Product.unitPlace ⟨p,hp.out⟩ h2 unit unit
    change hilb ((3 : ℚ) : ℚ_[p]) ((3 : ℚ) : ℚ_[p]) = 1 at this
    simpa using this
  obtain ⟨x,y,z,hz,e⟩ := hilb_one.mp hh
  refine ⟨x,y,z/3,0,?_,by linear_combination -e/3⟩
  simpa using hz

theorem certificate :
    (∀ x y z w : ℚ_[3], x^2+y^2 = 3*z^2+21*w^2 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧
    HasPoint ℝ ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 3 → HasPoint ℚ_[p] := by
  refine ⟨atThree, ⟨Real.sqrt 3,0,1,0,by simp,by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩, ?_⟩
  intro p hp h3
  by_cases h : p = 2
  · subst p; exact atTwo
  exact other p h h3

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.Opening
