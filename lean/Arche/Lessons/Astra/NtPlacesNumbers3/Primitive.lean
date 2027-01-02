import Mathlib

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Primitive
noncomputable section
/-- Step 1. Minimise the sum of the three absolute values. -/
theorem reduced (X Y Z : ℤ) (e : X^3+6*Y^3 = 10*Z^3)
    (ht : ¬(X = 0 ∧ Y = 0 ∧ Z = 0)) :
    ∃ x y z : ℤ, x^3+6*y^3 = 10*z^3 ∧ IsCoprime x y ∧ ¬2 ∣ z := by
  classical
  have E : ∃ n : ℕ, ∃ x y z : ℤ, x^3+6*y^3 = 10*z^3 ∧
      ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x.natAbs+y.natAbs+z.natAbs = n := ⟨_,X,Y,Z,e,ht,rfl⟩
  obtain ⟨x,y,z,eq,nonzero,en⟩ := Nat.find_spec E
  have prim (p : ℕ) (hp : Nat.Prime p) (a : (p:ℤ) ∣ x) (b : (p:ℤ) ∣ y)
      (c : (p:ℤ) ∣ z) : False := by
    have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    obtain ⟨w,rfl⟩ := a
    obtain ⟨u,rfl⟩ := b
    obtain ⟨v,rfl⟩ := c
    have new : w^3+6*u^3 = 10*v^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 pr.ne_zero)
      linear_combination eq
    have nz : ¬(w = 0 ∧ u = 0 ∧ v = 0) := by
      rintro ⟨rfl,rfl,rfl⟩
      simp at nonzero
    have le := Nat.find_min' E (m := w.natAbs+u.natAbs+v.natAbs) ⟨w,u,v,new,nz,rfl⟩
    rw [← en] at le
    simp only [Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add] at le
    exact (not_lt_of_ge le) (lt_mul_of_one_lt_left (by omega) hp.one_lt)
  have co : IsCoprime x y := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp a b
    have da := Int.natCast_dvd.mpr a
    have db := Int.natCast_dvd.mpr b
    have nz : ¬p ∣ z.natAbs := fun c => prim p hp da db (Int.natCast_dvd.mpr c)
    have h : (p:ℤ)^3 ∣ 10*z^3 := by
      rw [← eq]
      exact dvd_add (pow_dvd_pow_of_dvd da 3)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db 3) _)
    have h' := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h'
    have d : p^3 ∣ 10 :=
      ((hp.coprime_iff_not_dvd.mpr nz).pow 3 3).dvd_of_dvd_mul_right h'
    have t := hp.two_le
    by_cases h2 : p = 2
    · subst p
      norm_num at d
    have bd := Nat.pow_le_pow_left (show 3 ≤ p from by omega) 3
    have := Nat.le_of_dvd (by decide : 0 < 10) d
    omega
  refine ⟨x,y,z,eq,co,?_⟩
  have two : Prime (2:ℤ) := by norm_num
  have dx : (2:ℤ) ∣ x^3 := ⟨5*z^3-3*y^3,by linear_combination eq⟩
  obtain ⟨u,rfl⟩ := two.dvd_of_dvd_pow dx
  rintro ⟨v,rfl⟩
  have d : 6*y^3 = 80*v^3-8*u^3 := by linear_combination eq
  have dy : (2:ℤ) ∣ y^3 := by omega
  exact prim 2 Nat.prime_two ⟨u,rfl⟩ (two.dvd_of_dvd_pow dy) ⟨v,rfl⟩

/-- After clearing denominators the equation is homogeneous of degree three. -/
theorem clearDen (x y z : ℚ) (eq : x^3+6*y^3 = 10*z^3)
    (bad : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ X Y Z : ℤ, X^3+6*Y^3 = 10*Z^3 ∧ IsCoprime X Y ∧ ¬2 ∣ Z := by
  let d : ℚ := x.den*y.den*z.den
  let X : ℤ := x.num*y.den*z.den
  let Y : ℤ := (x.den:ℤ)*y.num*z.den
  let Z : ℤ := (x.den:ℤ)*y.den*z.num
  have nz : d ≠ 0 := by
    have := x.den_pos
    have := y.den_pos
    have := z.den_pos
    unfold d
    positivity
  have e1 : d*x = X := by
    unfold X d
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  have e2 : d*y = Y := by
    unfold Y d
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  have e3 : d*z = Z := by
    unfold Z d
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  have e : (X:ℚ)^3+6*(Y:ℚ)^3 = 10*(Z:ℚ)^3 := by
    rw [← e1,← e2,← e3]
    linear_combination d^3*eq
  apply reduced X Y Z (by exact_mod_cast e)
  rintro ⟨a,b,c⟩
  simp [a,b,c,nz] at e1 e2 e3
  exact bad ⟨e1,e2,e3⟩

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Primitive
