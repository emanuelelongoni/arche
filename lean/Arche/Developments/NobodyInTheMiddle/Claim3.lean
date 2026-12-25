import Arche.Lessons.First.W1Numbers.Least
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim3

/-!
Certificate for the claim `m3` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the section
"One theorem, three proofs". The existence of a prime divisor is proved three times, with the three
tools of the page.
-/

open Arche.Lessons.First.W1Numbers.Least (strong_induction least_element no_descent)

/-- The definition of the page: greater than 1, and not a product of two smaller numbers. -/
def IsPrime (n : ℕ) : Prop := 1 < n ∧ ¬ ∃ a b, a < n ∧ b < n ∧ n = a * b

/-- In a product of two smaller numbers both factors are greater than 1. -/
theorem factors {n a b : ℕ} (ha : a < n) (hb : b < n) (h : n = a * b) : 1 < a ∧ 1 < b := by
  constructor
  · by_contra h1
    have : a * b ≤ 1 * b := Nat.mul_le_mul_right b (by omega)
    omega
  · by_contra h1
    have : a * b ≤ a * 1 := Nat.mul_le_mul_left a (by omega)
    omega

/-- A number `n > 1` is prime or a product of two numbers strictly between 1 and `n`. -/
theorem prime_or_product {n : ℕ} (hn : 1 < n) :
    IsPrime n ∨ ∃ a b, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ n = a * b := by
  by_cases h : ∃ a b, a < n ∧ b < n ∧ n = a * b
  · obtain ⟨a, b, ha, hb, e⟩ := h
    exact Or.inr ⟨a, b, (factors ha hb e).1, ha, (factors ha hb e).2, hb, e⟩
  · exact Or.inl ⟨hn, h⟩

/-- The definition of the page agrees with "only the divisors 1 and `n`". -/
theorem isPrime_iff_divisors (n : ℕ) : IsPrime n ↔ 1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n := by
  refine ⟨fun h => ⟨h.1, fun d hd => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · obtain ⟨e, he⟩ := hd
    by_contra no
    have hn := h.1
    have hd0 : d ≠ 0 := by rintro rfl; omega
    have he0 : e ≠ 0 := by rintro rfl; omega
    have hdn : d ≤ n := he ▸ Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero he0)
    have hen : 2 * e ≤ n := he ▸ Nat.mul_le_mul_right e (by omega)
    exact h.2 ⟨d, e, by omega, by omega, he⟩
  · rintro ⟨a, b, ha, hb, e⟩
    have := (factors ha hb e).1
    rcases h.2 a ⟨b, e⟩ with h' | h' <;> omega

/-- The definition of the page agrees with Mathlib's prime numbers. -/
theorem isPrime_iff (n : ℕ) : IsPrime n ↔ n.Prime := by
  rw [isPrime_iff_divisors, Nat.prime_def]
  rfl

/-- A divisor `d > 1` of `n` that is not prime is not the least one. -/
theorem smaller_divisor {n d : ℕ} (h1 : 1 < d) (hd : d ∣ n) (h : ¬ IsPrime d) :
    ∃ a, 1 < a ∧ a ∣ n ∧ a < d := by
  rcases prime_or_product h1 with hp | ⟨a, b, ha, had, -, -, e⟩
  · exact absurd hp h
  · exact ⟨a, ha, (Dvd.intro b e.symm).trans hd, had⟩

/-- First proof: by strong induction. -/
theorem by_strong_induction : ∀ n, 1 < n → ∃ p, IsPrime p ∧ p ∣ n := by
  refine strong_induction _ fun n ih hn => ?_
  rcases prime_or_product hn with hp | ⟨a, b, ha, han, -, -, e⟩
  · exact ⟨n, hp, dvd_rfl⟩
  · obtain ⟨p, hp, hpa⟩ := ih a han ha
    exact ⟨p, hp, hpa.trans (Dvd.intro b e.symm)⟩

/-- Second proof: the least divisor greater than 1 exists and is prime. -/
theorem by_least_element (n : ℕ) (hn : 1 < n) :
    ∃ p, (1 < p ∧ p ∣ n ∧ ∀ d, 1 < d → d ∣ n → p ≤ d) ∧ IsPrime p := by
  obtain ⟨p, ⟨h1, hd⟩, hmin⟩ := least_element {d | 1 < d ∧ d ∣ n} ⟨n, hn, dvd_rfl⟩
  refine ⟨p, ⟨h1, hd, fun d h h' => hmin d ⟨h, h'⟩⟩, by_contra fun h => ?_⟩
  obtain ⟨a, ha, han, hlt⟩ := smaller_divisor h1 hd h
  exact absurd (hmin a ⟨ha, han⟩) (Nat.not_le_of_lt hlt)

/-- Third proof: going down from divisor to divisor would not end. -/
theorem by_going_down (n : ℕ) (hn : 1 < n) : ∃ p, IsPrime p ∧ p ∣ n := by
  by_contra no
  have step : ∀ x : {d // 1 < d ∧ d ∣ n}, ∃ y : {d // 1 < d ∧ d ∣ n}, y.1 < x.1 := by
    rintro ⟨d, h1, hd⟩
    obtain ⟨a, ha, han, hlt⟩ := smaller_divisor h1 hd fun hp => no ⟨d, hp, hd⟩
    exact ⟨⟨a, ha, han⟩, hlt⟩
  choose next hnext using step
  refine no_descent ⟨fun k => (next^[k] ⟨n, hn, dvd_rfl⟩).1, fun k => ?_⟩
  beta_reduce
  rw [Function.iterate_succ_apply']
  exact hnext _

/-- The claim `m3`. -/
theorem certificate :
    -- the definition of the page agrees with the usual ones
    (∀ n, IsPrime n ↔ 1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n) ∧ (∀ n, IsPrime n ↔ n.Prime) ∧
    ∀ n, 1 < n →
      -- `n` is prime or `n = ab` with `1 < a, b < n`
      (IsPrime n ∨ ∃ a b, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ n = a * b) ∧
      -- a divisor greater than 1 that is not prime has a smaller one below it
      (∀ d, 1 < d → d ∣ n → ¬ IsPrime d → ∃ a, 1 < a ∧ a ∣ n ∧ a < d) ∧
      -- there is a least divisor greater than 1, and it is prime
      (∃ p, 1 < p ∧ p ∣ n ∧ ∀ d, 1 < d → d ∣ n → p ≤ d) ∧
      (∀ p, 1 < p → p ∣ n → (∀ d, 1 < d → d ∣ n → p ≤ d) → IsPrime p) ∧
      -- so `n` has a prime divisor
      ∃ p, IsPrime p ∧ p ∣ n := by
  refine ⟨isPrime_iff_divisors, isPrime_iff, fun n hn => ⟨prime_or_product hn,
    fun d => smaller_divisor, ?_, fun p h1 hd hmin => ?_, by_strong_induction n hn⟩⟩
  · obtain ⟨p, hp, -⟩ := by_least_element n hn
    exact ⟨p, hp⟩
  · obtain ⟨q, ⟨hq1, hqd, hq⟩, hqp⟩ := by_least_element n hn
    exact le_antisymm (hq p h1 hd) (hmin q hq1 hqd) ▸ hqp

end Arche.Developments.NobodyInTheMiddle.Claim3
