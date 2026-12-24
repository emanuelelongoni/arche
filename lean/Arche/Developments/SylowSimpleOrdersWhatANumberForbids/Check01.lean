import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.Algebra.IsPrimePow

namespace Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check01

open Shared

/-- Sylow's theorem allows `k` Sylow `p`-subgroups in a group of order `n`: `k` divides `n` and is
one modulo `p`. (Such a `k` is prime to `p`, so it divides the part of `n` prime to `p`.) -/
def Allowed (p n k : ℕ) : Prop := k ∣ n ∧ k % p = 1

/-- The argument of the reading works for `n`: for some prime divisor `p`, the order `n` does not
divide `k!` for any allowed number `k > 1`. -/
def Works (n : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ n ∧ ∀ k, Allowed p n k → 1 < k → ¬ n ∣ k.factorial

/-- The argument is sound: if it works for `n > 0`, and `n` is not a power of a prime, then no group
of order `n` is simple. -/
theorem sound {n : ℕ} (pos : 0 < n) (h : Works n) (hn : ¬ IsPrimePow n) (G : Type*) [Group G]
    (hG : Nat.card G = n) : ¬ IsSimpleGroup G := by
  intro simple
  obtain ⟨p, hp, d, hk⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have several : 1 < Nat.card (Sylow p G) := by
    refine severalOfSimple (hG ▸ d) fun P e => hn ?_
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
    have ha' : n = p ^ a := by rw [← hG, ← e]; exact ha
    refine (isPrimePow_nat_iff _).mpr ⟨p, a, hp, Nat.pos_of_ne_zero ?_, ha'.symm⟩
    rintro rfl
    rw [ha', pow_zero] at d
    exact hp.one_lt.ne' (Nat.dvd_one.mp d)
  have a := allowed (p := p) (G := G)
  rw [hG] at a
  exact hk _ a several (hG ▸ sylowDvdFactorial several)

/-- The argument works for `72` (with the prime `3`), `80` and `96` (with the prime `2`), where the
allowed numbers are the ones named in the explanation, and it does not work for `56`. Where it works
and the order is not a power of a prime, no group of that order is simple; so none of order `72`,
`80` or `96` is. -/
theorem certificate :
    (¬ Works 56 ∧ Works 72 ∧ Works 80 ∧ Works 96) ∧
    (∀ k, Allowed 3 72 k ↔ k = 1 ∨ k = 4) ∧ ¬ 72 ∣ Nat.factorial 4 ∧
    (∀ k, Allowed 2 80 k ↔ k = 1 ∨ k = 5) ∧ ¬ 80 ∣ Nat.factorial 5 ∧
    (∀ k, Allowed 2 96 k ↔ k = 1 ∨ k = 3) ∧ ¬ 96 ∣ Nat.factorial 3 ∧
    (Allowed 7 56 8 ∧ Allowed 2 56 7 ∧ 56 ∣ Nat.factorial 7 ∧ 56 ∣ Nat.factorial 8) ∧
    (∀ n, 0 < n → Works n → ¬ IsPrimePow n → ∀ (G : Type*) [Group G], Nat.card G = n →
      ¬ IsSimpleGroup G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 72 ∨ Nat.card G = 80 ∨ Nat.card G = 96 →
      ¬ IsSimpleGroup G) := by
  have bounded : ∀ p n (S : List ℕ), 0 < n →
      (∀ k ∈ List.range (n + 1), (k ∣ n ∧ k % p = 1) ↔ k ∈ S) → (∀ k ∈ S, k ≤ n) →
      ∀ k, Allowed p n k ↔ k ∈ S := by
    intro p n S hn h hS k
    constructor
    · intro a
      exact (h k (List.mem_range.mpr (by have := Nat.le_of_dvd hn a.1; omega))).mp a
    · intro a
      exact (h k (List.mem_range.mpr (by have := hS k a; omega))).mpr a
  have a72 : ∀ k, Allowed 3 72 k ↔ k = 1 ∨ k = 4 := by
    simpa using bounded 3 72 [1, 4] (by decide) (by decide +kernel) (by decide)
  have a80 : ∀ k, Allowed 2 80 k ↔ k = 1 ∨ k = 5 := by
    simpa using bounded 2 80 [1, 5] (by decide) (by decide +kernel) (by decide)
  have a96 : ∀ k, Allowed 2 96 k ↔ k = 1 ∨ k = 3 := by
    simpa using bounded 2 96 [1, 3] (by decide) (by decide +kernel) (by decide)
  have w72 : Works 72 := ⟨3, by decide, by decide, fun k a h => by
    rcases (a72 k).mp a with rfl | rfl
    · omega
    · decide⟩
  have w80 : Works 80 := ⟨2, by decide, by decide, fun k a h => by
    rcases (a80 k).mp a with rfl | rfl
    · omega
    · decide⟩
  have w96 : Works 96 := ⟨2, by decide, by decide, fun k a h => by
    rcases (a96 k).mp a with rfl | rfl
    · omega
    · decide⟩
  have pp : ∀ n, n = 72 ∨ n = 80 ∨ n = 96 → ¬ IsPrimePow n := by
    intro n hn h
    obtain ⟨p, a, hp, ha, e⟩ := (isPrimePow_nat_iff _).mp h
    have two : 2 ∣ n := by rcases hn with rfl | rfl | rfl <;> decide
    have other : 3 ∣ n ∨ 5 ∣ n := by rcases hn with rfl | rfl | rfl <;> decide
    rw [← e] at two other
    have p2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow two)
    subst p2
    rcases other with o | o
    · exact absurd (Nat.prime_three.dvd_of_dvd_pow o) (by decide)
    · exact absurd (Nat.prime_five.dvd_of_dvd_pow o) (by decide)
  refine ⟨⟨?_, w72, w80, w96⟩, a72, by decide, a80, by decide, a96, by decide,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩,
    fun n pos h hn G _ hG => sound pos h hn G hG, ?_⟩
  · rintro ⟨p, hp, d, h⟩
    have : p ∣ 2 ^ 3 * 7 := by simpa using d
    rcases hp.dvd_mul.mp this with d | d
    · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
      subst e
      exact h 7 ⟨by decide, by decide⟩ (by decide) (by decide)
    · have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp d
      subst e
      exact h 8 ⟨by decide, by decide⟩ (by decide) (by decide)
  · intro G _ hG
    rcases hG with e | e | e
    · exact sound (by decide) w72 (pp _ (by simp)) G e
    · exact sound (by decide) w80 (pp _ (by simp)) G e
    · exact sound (by decide) w96 (pp _ (by simp)) G e

end Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check01
