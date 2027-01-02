import Arche.Lessons.Rings.MinusNineteen

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Primes
open Arche.Minus19 QuadraticAlgebra

def value (n : ℤ) := n^2+n+5

lemma factor (n : ℤ) : (value n : R) = (n+θ)*(n+1-θ) := by
  unfold value
  push_cast
  linear_combination coordinates.1

/-- A rational prime divides neither factor: their second coordinates
are 1 and −1, whereas every multiple of p has second coordinate divisible by p. -/
lemma fails_prime (n : ℤ) (p : ℕ) (hp : p.Prime) (h : (p : ℤ) ∣ value n) :
    ¬ Prime (p : R) := by
  have hd : (p : R) ∣ (n+θ)*(n+1-θ) := by
    rw [← factor]
    simpa using map_dvd (Int.castRingHom R) h
  have no (z : R) (hz : z.im.natAbs = 1) (hdz : (p : R) ∣ z) : False := by
    obtain ⟨w, hw⟩ := hdz
    have d : p ∣ z.im.natAbs := by
      rw [hw]
      simp [im_mul,Int.natAbs_mul]
    rw [hz] at d
    exact hp.not_dvd_one d
  intro prime
  exact (prime.dvd_or_dvd hd).elim (no _ (by simp [θ])) (no _ (by simp [θ]))

lemma norm_factor (p : ℕ) (hp : p.Prime) (bad : ¬ Prime (p : R)) :
    ∃ x : R, N x = p := by
  let _ : IsPrincipalIdealRing R := principal
  have hn : (p : R) ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    simp [hp.ne_zero] at this
  have nonunit : ¬ IsUnit (p : R) := by
    intro h
    have h2 := hp.two_le
    rcases (units _).mp h with h|h <;>
      have e := congrArg QuadraticAlgebra.re h <;> simp at e; omega
  have reducible : ¬ Irreducible (p : R) := mt Irreducible.prime bad
  obtain ⟨x,y,hxy,hx,hy⟩ : ∃ x y : R, (p : R) = x*y ∧ ¬ IsUnit x ∧ ¬ IsUnit y := by
    simpa [irreducible_iff, nonunit, not_forall, not_or] using reducible
  rw [hxy] at hn
  have lx := lower (left_ne_zero_of_mul hn) hx
  have ly := lower (right_ne_zero_of_mul hn) hy
  have eq : N x * N y = (p : ℤ)^2 := by rw [← mult, ← hxy]; simp [N]
  have e : (N x).natAbs * (N y).natAbs = p^2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs eq
  have ne₁ : (N x).natAbs ≠ 1 := by omega
  have ne₂ : (N y).natAbs ≠ 1 := by omega
  have ex := ((hp.mul_eq_prime_sq_iff ne₁ ne₂).mp e).1
  exact ⟨x,by omega⟩

lemma represented (n : ℤ) (p : ℕ) (hp : p.Prime) (h : (p : ℤ) ∣ value n) :
    ∃ a b : ℤ, (p : ℤ) = a^2+a*b+5*b^2 := by
  obtain ⟨x,hx⟩ := norm_factor p hp (fails_prime n p hp h)
  exact ⟨x.re,x.im,hx.symm⟩

lemma excluded (n : ℤ) : ¬ (2:ℤ) ∣ value n ∧ ¬ (3:ℤ) ∣ value n := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := represented n 2 Nat.prime_two h
    exact (arithmetic.2.1 ⟨a,b⟩).1 e.symm
  · intro h
    obtain ⟨a,b,e⟩ := represented n 3 Nat.prime_three h
    exact (arithmetic.2.1 ⟨a,b⟩).2 e.symm

/-- Every composite value has a prime divisor at least five with
square at most the value. Thus 25, attained at n = 4, is the first. -/
lemma composite (n : ℤ) (h : ¬ (value n).toNat.Prime) : 25 ≤ value n := by
  have hn : 5 ≤ value n := by
    unfold value
    rcases le_or_gt 0 n with h|h
    · nlinarith
    · nlinarith [show n ≤ -1 by omega]
  let m := (value n).toNat
  have hmin : m.minFac.Prime := Nat.minFac_prime (by unfold m; omega)
  have d : (m.minFac : ℤ) ∣ value n := by
    have e : (m : ℤ) = value n := by unfold m; omega
    rw [← e]
    exact_mod_cast Nat.minFac_dvd m
  have big : 5 ≤ m.minFac := by
    have a := hmin.two_le
    by_contra! hsmall
    have c : m.minFac = 2 ∨ m.minFac = 3 := by
      by_contra! hh
      rw [show m.minFac = 4 by omega] at hmin
      exact absurd hmin (by decide)
    rcases c with e|e
    · rw [e] at d; exact (excluded n).1 d
    · rw [e] at d; exact (excluded n).2 d
  have sm : m.minFac^2 ≤ m := Nat.minFac_sq_le_self (by unfold m; omega) h
  have : 25 ≤ m := by nlinarith
  unfold m at this
  omega

theorem certificate :
    (∀ n : ℤ, ((n : R)^2+n+5) = (n+θ)*(n+1-θ)) ∧
    (∀ (n : ℤ) (p : ℕ), p.Prime → (p : ℤ) ∣ n^2+n+5 →
      ¬ Prime (p : R) ∧ ∃ a b : ℤ, (p : ℤ) = a^2+a*b+5*b^2) ∧
    (∀ n : ℤ, ¬ (2:ℤ) ∣ n^2+n+5 ∧ ¬ (3:ℤ) ∣ n^2+n+5) ∧
    (∀ n : ℤ, ¬ (value n).toNat.Prime → 25 ≤ value n) ∧
    (∀ n : ℕ, n ≤ 3 → (value n).toNat.Prime) ∧
    value 0 = 5 ∧ value 1 = 7 ∧ value 2 = 11 ∧ value 3 = 17 ∧
    value 4 = 5^2 ∧ ¬ (value 4).toNat.Prime := by
  refine ⟨fun n => by simpa [value] using factor n,
    fun n p hp h => ⟨fails_prime n p hp h,represented n p hp h⟩,excluded,composite,?_,by decide⟩
  intro n hn
  by_contra h
  have := composite n h
  interval_cases n <;> norm_num [value] at this

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Primes
