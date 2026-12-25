import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Invertible power series: the coefficients of the inverse are found one after another. -/

namespace Arche.Lessons.First.W9Series.Invertible

open Finset PowerSeries

variable {R : Type*} [CommRing R]

/-- Step 1. The coefficient of `X^0` in `AB` is `a₀b₀`. -/
lemma first_coefficient {A B : R⟦X⟧} (h : A * B = 1) : coeff 0 A * coeff 0 B = 1 := by
  have e := congrArg (coeff 0) h
  simpa [coeff_mul] using e

/-- The coefficients of the inverse: `b₀ = u` and `bₙ = -u (a₁bₙ₋₁ + ⋯ + aₙb₀)`. -/
def b (a : ℕ → R) (u : R) : ℕ → R
  | 0 => u
  | n + 1 => -u * ∑ i : Fin (n + 1), a (i + 1) * b a u (n - i)
decreasing_by omega

lemma b_succ (a : ℕ → R) (u : R) (n : ℕ) :
    b a u (n + 1) = -u * ∑ i ∈ range (n + 1), a (i + 1) * b a u (n - i) := by
  rw [b, Finset.sum_range (fun i => a (i + 1) * b a u (n - i))]

/-- Step 2. The series with these coefficients is an inverse. -/
lemma built (A : R⟦X⟧) (u : R) (hu : coeff 0 A * u = 1) :
    A * mk (b (fun n => coeff n A) u) = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
  simp only [coeff_mk, Nat.sub_zero]
  cases n with
  | zero => simpa [b] using hu
  | succ n =>
    rw [b_succ]
    simp only [Nat.add_sub_add_right, coeff_one, Nat.succ_ne_zero, ite_false]
    linear_combination (-∑ i ∈ range (n + 1),
      coeff (i + 1) A * b (fun n => coeff n A) u (n - i)) * hu

/-- The series `1 + B + B² + ⋯`: its `n`-th coefficient is that of `1 + B + ⋯ + Bⁿ`. -/
noncomputable def geo (B : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => coeff n (∑ k ∈ range (n + 1), B ^ k)

/-- Step 3. `B^k` has no terms of degree less than `k`: each factor contributes an `X`. -/
lemma low {B : R⟦X⟧} (hB : coeff 0 B = 0) {n k : ℕ} (h : n < k) : coeff n (B ^ k) = 0 := by
  have d : (X : R⟦X⟧) ∣ B := X_dvd_iff.mpr (by simpa using hB)
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd d k) n h

/-- Step 3. The coefficient of `X^n` is the same in all sums `1 + ⋯ + B^m` with `m ≥ n`. -/
lemma stable {B : R⟦X⟧} (hB : coeff 0 B = 0) {n m : ℕ} (h : n ≤ m) :
    coeff n (∑ k ∈ range (m + 1), B ^ k) = coeff n (geo B) := by
  rw [geo, coeff_mk, map_sum, map_sum]
  symm
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  exact low hB (by simpa using hk)

/-- Step 3. `(1 - B) S = 1`, by comparison with `(1 - B)(1 + ⋯ + B^m) = 1 - B^(m+1)`. -/
lemma geometric {B : R⟦X⟧} (hB : coeff 0 B = 0) : (1 - B) * geo B = 1 := by
  ext n
  have finite : (1 - B) * ∑ k ∈ range (n + 1), B ^ k = 1 - B ^ (n + 1) := mul_neg_geom_sum B _
  have e := congrArg (coeff n) finite
  rw [map_sub, low hB (Nat.lt_succ_self n), sub_zero] at e
  rw [← e, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [stable hB (by have := mem_antidiagonal.mp hp; omega)]

/-- comb.genfun.invertible.proof. Part (a), part (b) and the two examples. An inverse of `1 - B`
is unique, so (b) says that `1/(1-B)` is the series `1 + B + B² + ⋯`. -/
theorem invertible (R : Type*) [CommRing R] :
    (∀ A : R⟦X⟧, (∃ B, A * B = 1) ↔ ∃ u : R, coeff 0 A * u = 1) ∧
    (∀ B : R⟦X⟧, coeff 0 B = 0 →
      (∀ n m, n ≤ m → coeff n (∑ k ∈ range (m + 1), B ^ k) = coeff n (geo B)) ∧
      (1 - B) * geo B = 1 ∧ ∀ S, (1 - B) * S = 1 → S = geo B) ∧
    (1 - X : R⟦X⟧) * mk (fun _ => 1) = 1 ∧
    (1 - C 2 * X : R⟦X⟧) * mk (fun n => 2 ^ n) = 1 := by
  have ex (r : R) : (1 - C r * X : R⟦X⟧) * mk (fun n => r ^ n) = 1 := by
    have h0 : coeff 0 (C r * X : R⟦X⟧) = 0 := by simp
    have : mk (fun n => r ^ n) = geo (C r * X : R⟦X⟧) := by
      ext n
      rw [geo, coeff_mk, coeff_mk, map_sum, sum_eq_single n]
      · rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro k _ hk
        rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, ite_eq_right hk.symm, mul_zero]
      · simp
    rw [this, geometric h0]
  refine ⟨fun A => ⟨fun ⟨B, h⟩ => ⟨_, first_coefficient h⟩, fun ⟨u, h⟩ => ⟨_, built A u h⟩⟩,
    fun B hB => ⟨fun n m h => stable hB h, geometric hB, fun S hS => ?_⟩, ?_, ex 2⟩
  · calc S = ((1 - B) * geo B) * S := by rw [geometric hB, one_mul]
      _ = geo B * ((1 - B) * S) := by ring
      _ = geo B := by rw [hS, mul_one]
  · simpa using ex 1

end Arche.Lessons.First.W9Series.Invertible
