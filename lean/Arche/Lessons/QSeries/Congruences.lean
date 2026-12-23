import Mathlib
import Arche.Lessons.QSeries.Cube

namespace Arche.Lessons.QSeries.Congruences
open PowerSeries Finset Shared
open Arche.Lessons.Partitions.Recursion (E P p euler_eq)
open Arche.Lessons.Partitions.Pentagonal (pent twice off byJacobi)
noncomputable section

/-- Step 1. If the coefficients of `q^(lk)` in `q^δ E^(l-1)` are divisible by the prime `l`, then so
are the numbers `p(lk-δ)`. -/
theorem reduction (l : ℕ) [Fact l.Prime] (δ : ℕ)
    (h : ∀ k, (l:ℤ) ∣ coeff (l*k) (X^δ * E^(l-1))) (k : ℕ) (hk : δ ≤ l*k) :
    (l:ℤ) ∣ p (l*k-δ) := by
  have c : p (l*k-δ) = coeff (l*k) (X^δ * P) := by
    rw [coeff_X_pow_mul', ite_eq_left hk, P, coeff_mk]
  rw [c, ← red_zero, map_mul, P_eq l, ← mul_assoc, ← map_pow, ← map_mul]
  apply same_class
  intro i hi
  rw [Nat.mul_mod_right] at hi
  obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  exact (red_zero l _ _).mpr (h j)

/-- The exponents of `E` are the numbers `r(3r+1)/2`. -/
lemma exponent_one {i : ℕ} (h : coeff i E ≠ 0) : ∃ r : ℤ, 2*(i:ℤ) = r*(3*r+1) := by
  by_contra! n
  apply h
  rw [euler_eq, byJacobi]
  apply off
  rintro r rfl
  apply n r
  have t := twice r
  have q : 0 ≤ 3*r^2+r := by
    rcases le_or_gt 0 r with g | g
    · positivity
    · nlinarith [show r ≤ -1 by omega]
  rw [show r*(3*r+1) = 3*r^2+r by ring]
  omega

/-- The exponents of `E^3` are the numbers `s(s+1)/2`, with coefficient `±(2s+1)`. -/
lemma exponent_three {j : ℕ} (h : coeff j (E^3) ≠ 0) :
    ∃ s : ℕ, 2*(j:ℤ) = s*(s+1) ∧ (2*s+1 : ℤ) ∣ coeff j (E^3) := by
  by_contra! n
  apply h
  apply Cube.off_triangles
  rintro s rfl
  refine n s ?_ ?_
  · have := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self s))
    have t : (((s*(s+1)/2*2 : ℕ)) : ℤ) = ((s*(s+1) : ℕ) : ℤ) := congrArg _ this
    push_cast at t ⊢
    linarith
  · rw [Cube.at_triangle]
    exact dvd_mul_left _ _

/-- Squares are `0`, `1`, `4` modulo 5, and twice a square is `0`, `2`, `3`. -/
lemma mod_five : ∀ x y : ZMod 5, 2*x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide

/-- Squares are `0`, `1`, `2`, `4` modulo 7. -/
lemma mod_seven : ∀ x y : ZMod 7, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide

/-- Step 2, the coefficients of `q E · E^3`. -/
lemma five (k : ℕ) : (5:ℤ) ∣ coeff (5*k) (X^1 * E^(5-1)) := by
  rw [coeff_X_pow_mul']
  split_ifs with hk
  swap
  · exact dvd_zero _
  rw [show E^(5-1) = E * E^3 by ring, coeff_mul]
  apply dvd_sum
  rintro ⟨i, j⟩ hij
  have hij : i+j = 5*k-1 := mem_antidiagonal.mp hij
  by_cases hi : coeff i E = 0
  · simp [hi]
  by_cases hj : coeff j (E^3) = 0
  · simp [hj]
  obtain ⟨r, hr⟩ := exponent_one hi
  obtain ⟨s, hs, hd⟩ := exponent_three hj
  have e : 8*(5*(k:ℤ)) = 2*(r+1)^2 + (2*s+1)^2 + 10*r^2 + 5 := by
    have : (i:ℤ)+j = 5*k-1 := by omega
    linear_combination -8*this + 4*hr + 4*hs
  have z := congrArg (Int.cast : ℤ → ZMod 5) e
  push_cast at z
  have f : (5 : ZMod 5) = 0 := by decide
  have g := (mod_five (r+1) (2*s+1) (by linear_combination -z + (8*(k:ZMod 5)-2*r^2-1)*f)).2
  have : (5:ℤ) ∣ 2*s+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    exact g
  exact (this.trans hd).mul_left _

/-- Step 3, the coefficients of `q² E^3 · E^3`. -/
lemma seven (k : ℕ) : (7:ℤ) ∣ coeff (7*k) (X^2 * E^(7-1)) := by
  rw [coeff_X_pow_mul']
  split_ifs with hk
  swap
  · exact dvd_zero _
  rw [show E^(7-1) = E^3 * E^3 by ring, coeff_mul]
  apply dvd_sum
  rintro ⟨i, j⟩ hij
  have hij : i+j = 7*k-2 := mem_antidiagonal.mp hij
  by_cases hi : coeff i (E^3) = 0
  · simp [hi]
  by_cases hj : coeff j (E^3) = 0
  · simp [hj]
  obtain ⟨r, hr, hc⟩ := exponent_three hi
  obtain ⟨s, hs, hd⟩ := exponent_three hj
  have e : 8*(7*(k:ℤ)) = (2*r+1)^2 + (2*s+1)^2 + 14 := by
    have : (i:ℤ)+j = 7*k-2 := by omega
    linear_combination -8*this + 4*hr + 4*hs
  have z := congrArg (Int.cast : ℤ → ZMod 7) e
  push_cast at z
  have f : (7 : ZMod 7) = 0 := by decide
  have g := (mod_seven (2*r+1) (2*s+1) (by linear_combination -z + (8*(k:ZMod 7)-2)*f)).2
  have : (7:ℤ) ∣ 2*s+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact g
  exact (this.trans hd).mul_left _

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- nt.q-series.congruences.proof. Ramanujan's congruences modulo 5 and 7. -/
theorem congruences (n : ℕ) :
    5 ∣ Fintype.card (Nat.Partition (5*n+4)) ∧ 7 ∣ Fintype.card (Nat.Partition (7*n+5)) := by
  constructor
  · have h := reduction 5 1 five (n+1) (by omega)
    rw [show 5*(n+1)-1 = 5*n+4 by omega] at h
    exact Int.natCast_dvd_natCast.mp h
  · have h := reduction 7 2 seven (n+1) (by omega)
    rw [show 7*(n+1)-2 = 7*n+5 by omega] at h
    exact Int.natCast_dvd_natCast.mp h

end
end Arche.Lessons.QSeries.Congruences
