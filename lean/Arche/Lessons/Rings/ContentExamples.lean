import Mathlib
import Arche.Lessons.Rings.FractionContent

set_option autoImplicit false

namespace Arche.ContentExamples

open Polynomial

noncomputable section

def intPoly : ℤ[X] := C 30 - C 10 * X + C 70 * X^2
def intPart : ℤ[X] := C 3 - X + C 7 * X^2
def ratPoly : ℚ[X] := C (18/25) + C (63/10) * X + C (3/35) * X^2
def ratPart : ℤ[X] := C 84 + C 735 * X + C 10 * X^2

private theorem intPrimitive : intPart.IsPrimitive := by
  intro r hr
  have h := ((C_dvd_iff_dvd_coeff _ _).mp hr) 1
  norm_num [intPart, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_X] at h
  exact isUnit_of_dvd_one h

private theorem ratPrimitive : ratPart.IsPrimitive := by
  intro r hr
  have h := (C_dvd_iff_dvd_coeff _ _).mp hr
  have a := h 0
  have b := h 1
  have c := h 2
  norm_num [ratPart, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X] at a b c
  apply isUnit_of_dvd_one
  have d := dvd_sub (dvd_add (dvd_mul_of_dvd_right a 4) b) (dvd_mul_of_dvd_right c 107)
  norm_num at d
  exact d

/-- Signed exponent for the nonzero rational coefficients below. -/
def exponent (q : ℚ) (p : ℕ) : ℤ :=
  (q.num.natAbs.factorization p : ℤ) - q.den.factorization p

theorem exponentTable (p : ℕ) :
    (exponent 30 p, exponent (-10) p, exponent 70 p, exponent 10 p) =
      (if p = 2 ∨ p = 5 then (1,1,1,1)
       else if p = 3 then (1,0,0,0)
       else if p = 7 then (0,0,1,0) else (0,0,0,0)) ∧
    (exponent (18/25) p, exponent (63/10) p, exponent (3/35) p, exponent (3/350) p) =
      (if p = 2 then (1,-1,0,-1)
       else if p = 3 then (2,2,1,1)
       else if p = 5 then (-2,-1,-1,-2)
       else if p = 7 then (0,1,-1,-1) else (0,0,0,0)) := by
  have h10 : (10 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 5 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide]
    simp only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).factorization,
      (by decide : Nat.Prime 5).factorization]
  have h30 : (30 : ℕ).factorization =
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 5 1 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by decide]
    simp only [Nat.factorization_mul (by decide : (2 * 3 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).factorization,
      (by decide : Nat.Prime 3).factorization,
      (by decide : Nat.Prime 5).factorization]
  have h70 : (70 : ℕ).factorization =
      Finsupp.single 2 1 + Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (70 : ℕ) = 2 * 5 * 7 by decide]
    simp only [Nat.factorization_mul (by decide : (2 * 5 : ℕ) ≠ 0) (by decide : (7 : ℕ) ≠ 0),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).factorization,
      (by decide : Nat.Prime 5).factorization,
      (by decide : Nat.Prime 7).factorization]
  have h18 : (18 : ℕ).factorization =
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 3 1 := by
    rw [show (18 : ℕ) = 2 * 3 * 3 by decide]
    simp only [Nat.factorization_mul (by decide : (2 * 3 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).factorization,
      (by decide : Nat.Prime 3).factorization]
  have h25 : (25 : ℕ).factorization = Finsupp.single 5 1 + Finsupp.single 5 1 := by
    rw [show (25 : ℕ) = 5 * 5 by decide]
    simp only [Nat.factorization_mul (by decide : (5 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      (by decide : Nat.Prime 5).factorization]
  have h63 : (63 : ℕ).factorization =
      Finsupp.single 3 1 + Finsupp.single 3 1 + Finsupp.single 7 1 := by
    rw [show (63 : ℕ) = 3 * 3 * 7 by decide]
    simp only [Nat.factorization_mul (by decide : (3 * 3 : ℕ) ≠ 0) (by decide : (7 : ℕ) ≠ 0),
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      (by decide : Nat.Prime 3).factorization,
      (by decide : Nat.Prime 7).factorization]
  have h35 : (35 : ℕ).factorization = Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (35 : ℕ) = 5 * 7 by decide]
    simp only [Nat.factorization_mul (by decide : (5 : ℕ) ≠ 0) (by decide : (7 : ℕ) ≠ 0),
      (by decide : Nat.Prime 5).factorization,
      (by decide : Nat.Prime 7).factorization]
  have h350 : (350 : ℕ).factorization =
      Finsupp.single 2 1 + Finsupp.single 5 1 + Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (350 : ℕ) = 2 * 5 * 5 * 7 by decide]
    simp only [Nat.factorization_mul (by decide : (2 * 5 * 5 : ℕ) ≠ 0) (by decide : (7 : ℕ) ≠ 0),
      Nat.factorization_mul (by decide : (2 * 5 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).factorization,
      (by decide : Nat.Prime 5).factorization,
      (by decide : Nat.Prime 7).factorization]
  have frac (a b : ℤ) (hb : 0 < b) (h : Nat.Coprime a.natAbs b.natAbs) :
      exponent (a/b) p = (a.natAbs.factorization p : ℤ) - b.natAbs.factorization p := by
    have d := congrArg Int.natAbs (Rat.den_div_eq_of_coprime hb h)
    rw [Int.natAbs_natCast] at d
    unfold exponent
    rw [Rat.num_div_eq_of_coprime hb h,d]
  have e18t25 := frac 18 25 (by decide) (by decide)
  have e63t10 := frac 63 10 (by decide) (by decide)
  have e3t35 := frac 3 35 (by decide) (by decide)
  have e3t350 := frac 3 350 (by decide) (by decide)
  norm_num at e18t25 e63t10 e3t35 e3t350
  rw [e18t25,e63t10,e3t35,e3t350]
  simp only [exponent,
    show (30 : ℚ).num.natAbs = 30 by decide, show (30 : ℚ).den = 1 by decide,
    show (-10 : ℚ).num.natAbs = 10 by decide, show (-10 : ℚ).den = 1 by decide,
    show (70 : ℚ).num.natAbs = 70 by decide, show (70 : ℚ).den = 1 by decide,
    show (10 : ℚ).num.natAbs = 10 by decide, show (10 : ℚ).den = 1 by decide]
  simp only [h10,h30,h70,h18,h25,h63,h35,h350,Nat.factorization_one,
    Finsupp.add_apply,Finsupp.single_apply,Finsupp.zero_apply]
  by_cases a : p = 2
  · subst p; norm_num
  by_cases b : p = 3
  · subst p; norm_num
  by_cases c : p = 5
  · subst p; norm_num
  by_cases d : p = 7
  · subst p; norm_num
  simp [a,b,c,d,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

private def hasMinimum (t : ℤ × ℤ × ℤ × ℤ) : Prop :=
  min t.1 (min t.2.1 t.2.2.1) = t.2.2.2

theorem integerExample :
    intPoly = C 10 * intPart ∧ intPart.IsPrimitive ∧
    intPart.content = 1 ∧ intPoly.content = 10 ∧
    (∀ p : ℕ, min (exponent 30 p) (min (exponent (-10) p) (exponent 70 p)) =
      exponent 10 p ∧ exponent 10 p = if p = 2 ∨ p = 5 then 1 else 0) := by
  have eq : intPoly = C 10 * intPart := by
    unfold intPoly intPart
    simp only [map_ofNat]
    ring
  refine ⟨eq,intPrimitive,intPrimitive.content_eq_one,?_,?_⟩
  · rw [eq,content_C_mul,intPrimitive.content_eq_one,mul_one]
    decide
  intro p
  have t := (exponentTable p).1
  constructor
  · change hasMinimum (exponent 30 p, exponent (-10) p, exponent 70 p, exponent 10 p)
    rw [t]
    split_ifs <;> norm_num [hasMinimum, min_def]
  · have h := congrArg (fun z : ℤ × ℤ × ℤ × ℤ => z.2.2.2) t
    split_ifs at * <;> exact h

theorem rationalCalculation :
    ratPoly = C (3/350 : ℚ) * ratPart.map (algebraMap ℤ ℚ) ∧ ratPart.IsPrimitive ∧
    ratPart.content = 1 ∧
    (18/25 : ℚ) = 2 * 3^2 * 5^(-2 : ℤ) ∧
    (63/10 : ℚ) = 2^(-1 : ℤ) * 3^2 * 5^(-1 : ℤ) * 7 ∧
    (3/35 : ℚ) = 3 * 5^(-1 : ℤ) * 7^(-1 : ℤ) ∧
    (3/350 : ℚ) = 2^(-1 : ℤ) * 3 * 5^(-2 : ℤ) * 7^(-1 : ℤ) ∧
    (∀ p : ℕ, min (exponent (18/25) p) (min (exponent (63/10) p) (exponent (3/35) p)) =
      exponent (3/350) p ∧ exponent (3/350) p =
      if p = 2 then -1 else if p = 3 then 1 else if p = 5 then -2 else if p = 7 then -1 else 0) := by
  refine ⟨?_,ratPrimitive,ratPrimitive.content_eq_one,by norm_num,by norm_num,
    by norm_num,by norm_num,?_⟩
  · simp only [ratPoly,ratPart,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      map_C,map_X]
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc]
    rw [← map_mul,← map_mul,← map_mul]
    norm_num
  intro p
  have t := (exponentTable p).2
  constructor
  · change hasMinimum (exponent (18/25) p, exponent (63/10) p, exponent (3/35) p, exponent (3/350) p)
    rw [t]
    split_ifs <;> norm_num [hasMinimum, min_def]
  · have h := congrArg (fun z : ℤ × ℤ × ℤ × ℤ => z.2.2.2) t
    split_ifs at * <;> exact h

theorem rationalContent : (3/350 : ℚ) ∈ Arche.FractionContent.contents ℤ ratPoly :=
  (Arche.FractionContent.extractAll ratPoly _).mpr
    ⟨ratPart,rationalCalculation.1,rationalCalculation.2.1⟩

theorem rationalExample :
    (3/350 : ℚ) ∈ Arche.FractionContent.contents ℤ ratPoly ∧
    ratPoly = C (3/350 : ℚ) * ratPart.map (algebraMap ℤ ℚ) ∧ ratPart.IsPrimitive ∧
    ratPart.content = 1 ∧
    (18/25 : ℚ) = 2 * 3^2 * 5^(-2 : ℤ) ∧
    (63/10 : ℚ) = 2^(-1 : ℤ) * 3^2 * 5^(-1 : ℤ) * 7 ∧
    (3/35 : ℚ) = 3 * 5^(-1 : ℤ) * 7^(-1 : ℤ) ∧
    (3/350 : ℚ) = 2^(-1 : ℤ) * 3 * 5^(-2 : ℤ) * 7^(-1 : ℤ) ∧
    (∀ p : ℕ, min (exponent (18/25) p) (min (exponent (63/10) p) (exponent (3/35) p)) =
      exponent (3/350) p ∧ exponent (3/350) p =
      if p = 2 then -1 else if p = 3 then 1 else if p = 5 then -2 else if p = 7 then -1 else 0) :=
  ⟨rationalContent,rationalCalculation⟩

theorem integerContent :
    (10 : ℚ) ∈ Arche.FractionContent.contents ℤ (intPoly.map (algebraMap ℤ ℚ)) := by
  apply (Arche.FractionContent.extractAll _ _).mpr
  exact ⟨intPart,by rw [integerExample.1,Polynomial.map_mul,map_C]; simp,intPrimitive⟩

end

end Arche.ContentExamples
