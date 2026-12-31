import Arche.Lessons.Astra.NtPlacesNumbers2.Shared

/-! Clear denominators in X³ + 6Y³ = 10 and remove common factors by descent on the last coordinate. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Primitive

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


def cop (x y : ℤ) := ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)

def Reduced : Prop := ∃ x y z : ℤ, x^3+6*y^3=10*z^3 ∧ z ≠ 0 ∧ cop x y

theorem no_cube {p : ℕ} (h : p.Prime) : ¬ (p : ℤ)^3 ∣ 10 := by
  intro d
  have dd : p^3 ∣ (10:ℕ) := by exact_mod_cast d
  have le := Nat.le_of_dvd (by decide : 0 < 10) dd
  have sm : p < 3 := by
    by_contra! e
    have := Nat.pow_le_pow_left e 3
    omega
  have min := h.two_le
  interval_cases p; contradiction

theorem reduce (x y z : ℤ) (e : x^3+6*y^3=10*z^3) (nz : z ≠ 0) : Reduced := by
  induction hn : z.natAbs using Nat.strong_induction_on generalizing x y z with
  | ind n ih =>
    by_cases xy : cop x y
    · exact ⟨x,y,z,e,nz,xy⟩
    unfold cop at xy
    push Not at xy
    obtain ⟨p,hp,⟨a,rfl⟩,⟨b,rfl⟩⟩ := xy
    have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have dvd : (p:ℤ)^3 ∣ 10*z^3 := ⟨a^3+6*b^3,by rw [← e]; ring⟩
    have dz : (p:ℤ) ∣ z := by
      by_contra h
      exact no_cube hp (prime.pow_dvd_of_dvd_mul_right 3 (mt prime.dvd_of_dvd_pow h) dvd)
    obtain ⟨c,rfl⟩ := dz
    have nc : c ≠ 0 := right_ne_zero_of_mul nz
    have lt : c.natAbs < n := by
      rw [← hn,Int.natAbs_mul,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr nc) hp.one_lt
    apply ih _ lt a b c _ nc rfl
    apply mul_left_cancel₀ (pow_ne_zero 3 prime.ne_zero)
    linear_combination e

theorem clear {x y : ℚ} (h : x^3 + 6*y^3 = 10) : Reduced := by
  apply reduce (x.num * y.den) (y.num * x.den) ((x.den:ℤ)*y.den)
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← x.mul_den_eq_num,← y.mul_den_eq_num]
    linear_combination ((x.den:ℚ)*y.den)^3*h
  · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)

end Arche.Lessons.Astra.NtPlacesNumbers2.Primitive
