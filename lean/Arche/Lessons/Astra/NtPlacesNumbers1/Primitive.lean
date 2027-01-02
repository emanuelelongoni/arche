import Arche.Lessons.Astra.NtPlacesNumbers1.Divide

namespace Arche.Lessons.Astra.NtPlacesNumbers1.Primitive
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers1

/-- Clear common factors before extracting a lattice of index |Z|. -/
lemma ints (X Y Z : ℤ) (e : X^3+6*Y^3 = 10*Z^3) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  classical
  by_contra ht
  have E : ∃ n : ℕ, ∃ x y z : ℤ, x^3+6*y^3 = 10*z^3 ∧
      ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x.natAbs+y.natAbs+z.natAbs = n := ⟨_,X,Y,Z,e,ht,rfl⟩
  obtain ⟨x,y,z,eq,nonzero,en⟩ := Nat.find_spec E
  have co : IsCoprime y z := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp a b
    have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    obtain ⟨u,eu⟩ := Int.natCast_dvd.mpr a
    obtain ⟨v,ev⟩ := Int.natCast_dvd.mpr b
    subst y z
    have d : (p:ℤ) ∣ x^3 := by
      exact ⟨(p:ℤ)^2*(10*v^3-6*u^3),by linear_combination eq⟩
    obtain ⟨w,ew⟩ := pr.dvd_of_dvd_pow d
    subst x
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
  have no : ¬(3:ℤ) ∣ z := by
    rintro ⟨v,rfl⟩
    have pr : Prime (3:ℤ) := by norm_num
    have d : (3:ℤ) ∣ x^3 := ⟨90*v^3-2*y^3,by linear_combination eq⟩
    obtain ⟨u,rfl⟩ := pr.dvd_of_dvd_pow d
    have c : 6*y^3 = 270*v^3-27*u^3 := by linear_combination eq
    have b : (3:ℤ) ∣ y^3 := by omega
    obtain ⟨w,rfl⟩ := pr.dvd_of_dvd_pow b
    obtain ⟨g,f,h⟩ := co
    have dd : (3:ℤ) ∣ 1 := ⟨g*w+f*v,by linear_combination -h⟩
    norm_num at dd
  exact Divide.impossible (fun ez => no (by rw [ez]; exact dvd_zero _)) no co eq

lemma global (x y z : ℚ) (eq : x^3+6*y^3 = 10*z^3) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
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
  obtain ⟨a,b,c⟩ := ints X Y Z (by exact_mod_cast e)
  simp [a,b,c,nz] at e1 e2 e3
  exact ⟨e1,e2,e3⟩

theorem trivial (x y z : ℚ) (eq : 3*x^3+4*y^3+5*z^3 = 0) : (x,y,z) = (0,0,0) := by
  have h := global (2*y) x (-z) (by linear_combination 2*eq)
  simp at h
  simp [h]

end
end Arche.Lessons.Astra.NtPlacesNumbers1.Primitive
