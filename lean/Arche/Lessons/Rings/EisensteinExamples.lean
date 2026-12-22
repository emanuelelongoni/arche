import Arche.Lessons.Rings.EisensteinElements

namespace Arche.EisensteinElements
open Polynomial
noncomputable section

def six : ℤ[X] := X^6 + C 10 * X^2 + C 15 * X + C 5

theorem sextic : six.map (Int.castRingHom (ZMod 5)) = X^6 ∧ Irreducible six := by
  constructor
  · have z : (5 : ZMod 5) = 0 := by decide
    have t : (10 : ZMod 5) = 0 := by decide
    have u : (15 : ZMod 5) = 0 := by decide
    simp only [six, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      Int.coe_castRingHom, Int.cast_ofNat, z, t, u, map_zero, zero_mul, add_zero]
  have m : six.Monic := by unfold six; monicity!
  refine applyElement (show Prime (5:ℤ) by norm_num) (n:=6) (by decide)
    (by unfold six; compute_degree!) ?_ ?_ ?_ m.isPrimitive
  · norm_num [six,coeff_X_pow,coeff_X]
  · intro i hi
    interval_cases i <;> norm_num [six,coeff_X_pow,coeff_X]
  · norm_num [six,coeff_X_pow,coeff_X]

def four : ℤ[X] := X^4 + C 8 * X^3 + C 28 * X^2 + C 48 * X + C 34

theorem quartic : Irreducible four ∧
    Irreducible (X^4 + C 8 * X^3 + C 28 * X^2 + C 48 * X + C 34 : ℚ[X]) := by
  have m : four.Monic := by unfold four; monicity!
  have irr : Irreducible four := by
    refine applyElement (show Prime (2:ℤ) by norm_num) (n:=4) (by decide)
      (by unfold four; compute_degree!) ?_ ?_ ?_ m.isPrimitive
    · norm_num [four,coeff_X_pow,coeff_X]
    · intro i hi
      interval_cases i <;> norm_num [four,coeff_X_pow,coeff_X]
    · norm_num [four,coeff_X_pow,coeff_X]
  refine ⟨irr,?_⟩
  simpa only [four, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, Int.coe_castRingHom, Int.cast_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast m.isPrimitive).mp irr

private theorem avoid {A : Type*} [CommRing A] [IsDomain A] {p a : A}
    (hp : Prime p) (h : ¬ p ∣ a) : ¬ p^2 ∣ a*p := by
  rw [sq,mul_comm a, mul_dvd_mul_iff_left hp.ne_zero]
  exact h

def realPrime : ℝ[X] := X^2 + C 3
def plane : Polynomial (ℝ[X]) :=
  C (C 5)*X^8 + C (C 4 * realPrime)*X^5 - C (C 7 * realPrime)

theorem realPlane : Prime realPrime ∧
    plane = C (C 5)*X^8 + C (C 4 * X^2)*X^5 + C (C 12)*X^5 - C (C 7 * X^2) - C (C 21) ∧
    Irreducible plane := by
  have d : realPrime.natDegree = 2 := by unfold realPrime; compute_degree!
  have n : realPrime ≠ 0 := by intro e; simp [e] at d
  have prime : Prime realPrime := by
    apply Irreducible.prime
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three d.ge (by omega),
      roots_eq_zero_iff_not_isRoot n]
    intro t
    simpa [realPrime,IsRoot] using (show 0 < t^2+3 by positivity).ne'
  have u : IsUnit (C 5 : ℝ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have v : IsUnit (C 7 : ℝ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have nt : ¬ realPrime ∣ C 5 := fun h => prime.not_isUnit (isUnit_of_dvd_unit h u)
  have nc : ¬ realPrime ∣ C 7 := fun h => prime.not_isUnit (isUnit_of_dvd_unit h v)
  have c : plane.coeff 8 = C 5 := by norm_num [plane,coeff_C_mul_X_pow,coeff_C,-map_mul]
  refine ⟨prime, ?_, ?_⟩
  · unfold plane realPrime
    simp only [mul_add,map_add,map_mul,map_ofNat]
    ring
  · apply applyElement prime (n:=8) (by decide)
    · unfold plane
      compute_degree!
    · rw [c]; exact nt
    · intro i hi
      interval_cases i <;> simp [plane,coeff_C,-map_mul]
    · simpa [plane,coeff_C_mul_X_pow,coeff_C,-map_mul] using avoid prime nc
    · intro a ha
      apply isUnit_of_dvd_unit _ u
      rw [← c]
      exact (C_dvd_iff_dvd_coeff _ _).mp ha 8

def pair : Polynomial (ℚ[X]) := X^2 + C ((X-1)*(X+1))

theorem circle : Prime (X+1 : ℚ[X]) ∧
    pair = C (X^2) + X^2 - 1 ∧ pair ≠ X^2 - C ((X-1)*(X+1)) ∧ Irreducible pair := by
  have prime : Prime (X+1 : ℚ[X]) := (irreducible_of_degree_eq_one (by compute_degree!)).prime
  have notdiv : ¬ (X+1 : ℚ[X]) ∣ X-1 := by
    rintro ⟨a,e⟩
    have := congrArg (eval (-1:ℚ)) e
    norm_num at this
  have m : pair.Monic := by unfold pair; monicity!
  refine ⟨prime,?_,?_,applyElement prime (n:=2) (by decide)
    (by unfold pair; compute_degree!) ?_ ?_ ?_ m.isPrimitive⟩
  · unfold pair
    rw [show (X-1)*(X+1 : ℚ[X]) = X^2-1 by ring, map_sub, map_one]
    ring
  · intro e
    have := congrArg (fun f : Polynomial (ℚ[X]) => eval 0 (eval 0 f)) e
    norm_num [pair] at this
  · simpa [pair,coeff_X_pow,coeff_C,-map_mul] using (mt isUnit_of_dvd_one prime.not_isUnit)
  · intro i hi
    interval_cases i <;> simp [pair,coeff_X_pow,coeff_C,-map_mul]
  · simpa [pair,coeff_X_pow,coeff_C,-map_mul] using avoid prime notdiv

end
end Arche.EisensteinElements
