import Mathlib

namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses1.Divide

/-- The displayed representative of a fraction, both as a product by an
inverse and as the unique solution with the required bounds. -/
def Represents (a : ZMod 1000) (b r : ℕ) : Prop :=
  IsUnit (b : ZMod 1000) ∧ r < 1000 ∧ a * (b : ZMod 1000)⁻¹ = r ∧
  ∀ x : ℕ, x < 1000 → ((b : ZMod 1000) * x = a ↔ x = r)

private lemma rep {a : ZMod 1000} {b r : ℕ} (co : b.Coprime 1000) (lt : r < 1000)
    (eq : (b : ZMod 1000) * r = a) : Represents a b r := by
  have unit := (ZMod.isUnit_iff_coprime b 1000).mpr co
  refine ⟨unit,lt,?_,?_⟩
  · rw [← eq,mul_comm (b : ZMod 1000),mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one]
  · intro x hx
    rw [← eq,unit.mul_right_inj]
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt lt] at hh
    · exact fun h => congrArg Nat.cast h

theorem fractions_shown :
    Represents (-1) 3 333 ∧ Represents 1 9 889 ∧ Represents 1 11 91 ∧
    3 * 333 = 999 ∧ 9 * 889 = 8001 ∧ 11 * 91 = 1001 :=
  ⟨rep (by decide) (by decide) (by decide),rep (by decide) (by decide) (by decide),
   rep (by decide) (by decide) (by decide),rfl,rfl,rfl⟩

private lemma criterion (a : ℕ) :
    IsUnit (a : ZMod 1000) ↔ ¬ 2 ∣ a ∧ ¬ 5 ∣ a := by
  rw [ZMod.isUnit_iff_coprime,show 1000 = (2*5)^3 by rfl,Nat.coprime_pow_right_iff (by decide),
    Nat.coprime_mul_iff_right,Nat.coprime_comm a 2,Nat.coprime_comm a 5,
    Nat.prime_two.coprime_iff_not_dvd,(by decide : Nat.Prime 5).coprime_iff_not_dvd]

theorem who_has_an_inverse :
    (∀ i : Fin 5, IsUnit (((![36,77,125,501,999] : Fin 5 → ℕ) i : ℕ) : ZMod 1000) ↔
      i = 1 ∨ i = 3 ∨ i = 4) ∧
    (∀ a : ℕ, IsUnit (a : ZMod 1000) ↔ ¬ 2 ∣ a ∧ ¬ 5 ∣ a) ∧
    (∀ p : ℕ, p.Prime → (p ∣ 1000 ↔ p = 2 ∨ p = 5)) ∧
    2 ∣ 36 ∧ 2 ∣ 1000 ∧ 5 ∣ 125 ∧ 5 ∣ 1000 := by
  refine ⟨?_,criterion,?_,by decide,by decide,by decide,by decide⟩
  · intro i
    rw [criterion]
    fin_cases i <;> decide
  · intro p hp
    rw [show 1000 = (2*5)^3 by rfl,hp.dvd_pow_iff_dvd (by decide),hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,Nat.prime_dvd_prime_iff_eq hp (by decide)]

theorem two_solutions_only :
    (∀ x : ZMod 10, x^2 = x → x^2 - x = 0) ∧
    (∀ x : ZMod 10, x^2 - x = 0 → x * (x-1) = 0) ∧
    (¬ ∀ x : ZMod 10, x * (x-1) = 0 → x = 0 ∨ x-1 = 0) ∧
    (∀ x : ZMod 10, x = 0 ∨ x-1 = 0 → x = 0 ∨ x = 1) ∧
    (5 * 4 = (0 : ZMod 10) ∧ 6 * 5 = (0 : ZMod 10)) ∧
    (∀ x : ZMod 10, x^2 = x ↔ x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6) ∧
    (∀ p : ℕ, p.Prime → ∀ x : ZMod p, x * (x-1) = 0 → x = 0 ∨ x-1 = 0) := by
  refine ⟨fun _ h => sub_eq_zero.mpr h,?_,?_,?_,by decide,by decide,?_⟩
  · intro x h
    rwa [mul_sub,mul_one,← pow_two]
  · intro h
    exact (by decide : ¬ ((5 : ZMod 10) = 0 ∨ (5 : ZMod 10)-1 = 0)) (h 5 (by decide))
  · exact fun _ h => h.imp_right sub_eq_zero.mp
  · intro p hp x h
    have : Fact p.Prime := ⟨hp⟩
    exact mul_eq_zero.mp h

end Arche.Lessons.Astra.ClaimsRingResiduesClasses1.Divide
