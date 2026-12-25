import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Arche.Developments.EachItsOwn.Claim2

/-!
Certificate for the claim `m2` of `dev.logic.objects.dependent.each-its-own`, stated in the section
"A proof that can be run".
-/

open Nat

/-- The number that Euclid's proof returns for `n`. -/
def euclid (n : ℕ) : ℕ := minFac (n ! + 1)

/-- It is the least divisor of `n! + 1` that is larger than `1`. -/
theorem euclid_isLeast (n : ℕ) : IsLeast {d | 1 < d ∧ d ∣ n ! + 1} (euclid n) :=
  have h : n ! + 1 ≠ 1 := by have := n.factorial_ne_zero; omega
  ⟨⟨(minFac_prime h).one_lt, minFac_dvd _⟩, fun _ hd => minFac_le_of_dvd hd.1 hd.2⟩

/-- The least divisor larger than `1` is prime: a divisor of it is `1` or not smaller. -/
theorem prime_of_isLeast {m p : ℕ} (h : IsLeast {d | 1 < d ∧ d ∣ m} p) : p.Prime := by
  refine Nat.prime_def.2 ⟨h.1.1, fun a ha => ?_⟩
  have hp : 0 < p := by have := h.1.1; omega
  have h0 := Nat.pos_of_dvd_of_pos ha hp
  by_cases h1 : a = 1
  · exact .inl h1
  · exact .inr (le_antisymm (Nat.le_of_dvd hp ha) (h.2 ⟨by omega, ha.trans h.1.2⟩))

/-- The numbers `2, ..., n` leave the remainder `1`. -/
theorem remainder {n d : ℕ} (h1 : 1 < d) (hn : d ≤ n) : (n ! + 1) % d = 1 := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by omega) hn), Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt h1]

/-- So a divisor larger than `1` is larger than `n`. -/
theorem lt_of_isLeast {n p : ℕ} (h : IsLeast {d | 1 < d ∧ d ∣ n ! + 1} p) : n < p := by
  by_contra hn
  have := remainder h.1.1 (not_lt.1 hn)
  rw [Nat.mod_eq_zero_of_dvd h.1.2] at this
  omega

/-- The next prime after `n`, with the proofs that the stronger type asks for. -/
def next (n : ℕ) :
    Σ' p : ℕ, n < p ∧ p.Prime ∧ ∀ q, n < q ∧ q < p → ¬ q.Prime :=
  have h : ∃ p, n < p ∧ p.Prime := ⟨euclid n, lt_of_isLeast (euclid_isLeast n),
    prime_of_isLeast (euclid_isLeast n)⟩
  ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hq hp => Nat.find_min h hq.2 ⟨hq.1, hp⟩⟩

/-- The claim `m2`. -/
theorem certificate :
    -- for every `n` the number `n! + 1` has a least divisor larger than `1`, and it is a prime larger
    -- than `n`
    (∀ n, ∃ p, IsLeast {d | 1 < d ∧ d ∣ n ! + 1} p) ∧
    (∀ n p, IsLeast {d | 1 < d ∧ d ∣ n ! + 1} p → p.Prime ∧ n < p) ∧
    -- so the type of the page has an element whose first members are these numbers
    (∃ h : (n : ℕ) → Σ' p : ℕ, n < p ∧ p.Prime,
      ∀ n, IsLeast {d | 1 < d ∧ d ∣ n ! + 1} (h n).1) ∧
    -- the table
    (1 ! + 1 = 2 ∧ 2 ! + 1 = 3 ∧ 3 ! + 1 = 7 ∧ 4 ! + 1 = 25 ∧ 5 ! + 1 = 121 ∧ 6 ! + 1 = 721 ∧
      721 = 7 * 103) ∧
    (IsLeast {d | 1 < d ∧ d ∣ 1 ! + 1} 2 ∧ IsLeast {d | 1 < d ∧ d ∣ 2 ! + 1} 3 ∧
      IsLeast {d | 1 < d ∧ d ∣ 3 ! + 1} 7 ∧ IsLeast {d | 1 < d ∧ d ∣ 4 ! + 1} 5 ∧
      IsLeast {d | 1 < d ∧ d ∣ 5 ! + 1} 11 ∧ IsLeast {d | 1 < d ∧ d ∣ 6 ! + 1} 7) ∧
    -- for `n = 3` the next prime is `5`, and not the value `7`
    (IsLeast {p | 3 < p ∧ p.Prime} 5 ∧ ¬ IsLeast {p | 3 < p ∧ p.Prime} 7) ∧
    -- a function with the stronger type exists, and the values of every such function are the next
    -- primes
    Nonempty ((n : ℕ) → Σ' p : ℕ, n < p ∧ p.Prime ∧ ∀ q, n < q ∧ q < p → ¬ q.Prime) ∧
    (∀ h : (n : ℕ) → Σ' p : ℕ, n < p ∧ p.Prime ∧ ∀ q, n < q ∧ q < p → ¬ q.Prime,
      ∀ n, IsLeast {p | n < p ∧ p.Prime} (h n).1) := by
  have five : IsLeast {p | 3 < p ∧ p.Prime} 5 := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun q hq => ?_⟩
    by_contra h
    have h4 : q = 4 := by have := hq.1; omega
    exact absurd (h4 ▸ hq.2) (by norm_num)
  have value : ∀ n p, euclid n = p → IsLeast {d | 1 < d ∧ d ∣ n ! + 1} p :=
    fun n _ h => h ▸ euclid_isLeast n
  refine ⟨fun n => ⟨_, euclid_isLeast n⟩, fun n p h => ⟨prime_of_isLeast h, lt_of_isLeast h⟩,
    ⟨fun n => ⟨euclid n, lt_of_isLeast (euclid_isLeast n), prime_of_isLeast (euclid_isLeast n)⟩,
      euclid_isLeast⟩, by decide, ?_, ⟨five, fun h => absurd (h.unique five) (by decide)⟩,
    ⟨next⟩, fun h n => ⟨⟨(h n).2.1, (h n).2.2.1⟩, fun q hq => ?_⟩⟩
  · refine ⟨value _ _ ?_, value _ _ ?_, value _ _ ?_, value _ _ ?_, value _ _ ?_, value _ _ ?_⟩ <;>
      norm_num [euclid, Nat.factorial]
  · by_contra hlt
    exact (h n).2.2.2 q ⟨hq.1, not_le.1 hlt⟩ hq.2

end Arche.Developments.EachItsOwn.Claim2
