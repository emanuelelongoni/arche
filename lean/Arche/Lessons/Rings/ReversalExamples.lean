import Arche.Lessons.Rings.SelfReciprocal
import Arche.Lessons.Rings.ReverseEisenstein

namespace Arche.Reciprocal
open Polynomial

theorem inverseExample :
    let f : ℚ[X] := X^2-C 2*X
    f.reverse = 1-C 2*X ∧ IsRoot f 2 ∧ IsRoot f.reverse (2:ℚ)⁻¹ := by
  let f : ℚ[X] := X^2-C 2*X
  have d : f.natDegree = 2 := by unfold f; compute_degree!
  have h : IsRoot f 2 := by norm_num [IsRoot,f]
  refine ⟨?_,h,(root f (by norm_num : (2:ℚ) ≠ 0)).2.mp h⟩
  change f.reverse = 1-C 2*X
  ext i
  rw [coeff_reverse,d]
  by_cases t : i ≤ 2
  · rw [revAt_le t]
    interval_cases i <;> norm_num [f,coeff_X_pow,coeff_one,coeff_X]
  rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by rw [show (1-C 2*X : ℚ[X]).natDegree = 1 by compute_degree!]; omega)]

theorem antiExample :
    let p : ℚ[X] := X-1
    Irreducible p ∧ p.reverse = -p ∧ (p*p).reverse = p*p ∧ p*p = X^2-2*X+1 := by
  let p : ℚ[X] := X-1
  have d : p.natDegree = 1 := by unfold p; compute_degree!
  have e : p.reverse = -p := by
    ext i
    rw [coeff_reverse,d,coeff_neg]
    by_cases t : i ≤ 1
    · rw [revAt_le t]
      interval_cases i <;> norm_num [p,coeff_one,coeff_X]
    rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),neg_zero]
  refine ⟨irreducible_of_degree_eq_one (by compute_degree!),e,?_,by ring⟩
  change (p*p).reverse = p*p
  rw [(laws p p).1,e,neg_mul_neg]

theorem exchangeExample :
    let p : ℚ[X] := C 2+C 4*X
    let q : ℚ[X] := C 2+X
    Irreducible p ∧ Irreducible q ∧ p = C 2*q.reverse ∧ q = C (2:ℚ)⁻¹*p.reverse ∧
    (p*q).reverse = p*q ∧ p*q = C 4+C 10*X+C 4*X^2 := by
  let p : ℚ[X] := C 2+C 4*X
  let q : ℚ[X] := C 2+X
  have dp : p.natDegree = 1 := by unfold p; compute_degree!
  have dq : q.natDegree = 1 := by unfold q; compute_degree!
  have a : p = C 2*q.reverse := by
    ext i
    rw [coeff_C_mul,coeff_reverse,dq]
    by_cases t : i ≤ 1
    · rw [revAt_le t]
      interval_cases i <;> norm_num [p,q]
    rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  have b : q = C (2:ℚ)⁻¹*p.reverse := by
    ext i
    rw [coeff_C_mul,coeff_reverse,dp]
    by_cases t : i ≤ 1
    · rw [revAt_le t]
      interval_cases i <;> norm_num [p,q]
    rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  refine ⟨irreducible_of_degree_eq_one (by compute_degree!),
    irreducible_of_degree_eq_one (by compute_degree!),a,b,?_,?_⟩
  · change (p*q).reverse = p*q
    calc (p*q).reverse = p.reverse*q.reverse := (laws p q).1
         _ = (C 2*C (2:ℚ)⁻¹)*(p.reverse*q.reverse) := by rw [← map_mul]; norm_num
         _ = C 2*q.reverse * (C (2:ℚ)⁻¹*p.reverse) := by ring
         _ = p*q := by rw [← a,← b]
  · simp only [map_ofNat]; ring

theorem backwardExample :
    let f : ℤ[X] := C 3 + C 4*X + C 2*X^2
    f.IsPrimitive ∧ Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) := by
  let f : ℤ[X] := C 3 + C 4*X + C 2*X^2
  have d : f.natDegree = 2 := by unfold f; compute_degree!
  have prim : f.IsPrimitive := by
    intro n h
    have d := (C_dvd_iff_dvd_coeff n f).mp h
    have x : n ∣ (3:ℤ) := by simpa [f] using d 0
    have y : n ∣ (4:ℤ) := by simpa [f] using d 1
    exact isUnit_of_dvd_one (by simpa using dvd_sub y x)
  have low : ∀ i : ℕ, 0 < i → (2:ℤ) ∣ f.coeff i := by
    intro i hi
    by_cases t : i ≤ 2
    · interval_cases i <;> norm_num [f,coeff_X,coeff_X_pow]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  have both := backward Nat.prime_two (show 0 < f.natDegree by omega) low
    (by rw [leadingCoeff,d]; norm_num [f,coeff_X,coeff_X_pow]) (by norm_num [f,coeff_X,coeff_X_pow])
  exact ⟨prim,both.2 prim,both.1⟩

end Arche.Reciprocal
