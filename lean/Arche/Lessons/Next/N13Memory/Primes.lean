import Arche.Lessons.Automata.Pumping
import Arche.Lessons.Automata.Divisible

/-! The binary forms of the prime numbers are not a regular language. -/

namespace Arche.Lessons.Next.N13Memory.Primes

open Arche.Lessons.Automata
open Arche.Lessons.Automata.Divisible (Word value shift digit)
open Arche.Lessons.Automata.Pumping (copies)

/-- The words over `{0,1}` that begin with 1 and are the binary form of a prime number. -/
def primes : Language (Fin 2) := {w | w.head? = some 1 ∧ (value w).Prime}

/-- Every positive number has a binary form that begins with 1. -/
lemma binary (m : ℕ) (hm : 1 ≤ m) : ∃ w : Word, w.head? = some 1 ∧ value w = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 1
    · exact ⟨[1], rfl, by simp [value, h]⟩
    · obtain ⟨w, hw, e⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨w ++ [⟨m % 2, by omega⟩], by simp [List.head?_append, hw], ?_⟩
      rw [digit, e]
      simp only
      omega

lemma value_lt (w : Word) : value w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [value]
  | append_singleton w a ih =>
    rw [digit, List.length_append, List.length_singleton, pow_succ]
    omega

/-- A word that begins with 1 has at least the value of the first digit. -/
lemma le_value (w : Word) (h : w.head? = some 1) : 2 ^ (w.length - 1) ≤ value w := by
  cases w with
  | nil => simp at h
  | cons a t =>
    obtain rfl : a = 1 := by simpa using h
    rw [show (1 : Fin 2) :: t = [1] ++ t from rfl, shift]
    simp [value]

lemma length_copies (y : Word) (k : ℕ) : (copies y k).length = k * y.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, List.length_append, ih]; ring

/-- The number `s_k = 1 + 2^l + 2^(2l) + ⋯ + 2^((k-1)l)`. -/
def s (l k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (2 ^ l) ^ i

lemma value_copies (y : Word) (k : ℕ) : value (copies y k) = value y * s y.length k := by
  induction k with
  | zero => simp [copies, s, value]
  | succ k ih =>
    have hs : s y.length (k + 1) = 2 ^ y.length * s y.length k + 1 := by
      simp only [s]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ']
    rw [copies, shift, ih, hs]
    ring

/-- The displayed formula of Step 2. -/
lemma value_pumped (x y z : Word) (k : ℕ) :
    value (x ++ copies y k ++ z) = value x * 2 ^ (k * y.length + z.length)
      + value y * 2 ^ z.length * s y.length k + value z := by
  rw [shift, shift, value_copies, length_copies, pow_add]
  ring

/-- Step 1. The piece to repeat. -/
lemma piece {Q : Type} [Fintype Q] (D : DFA (Fin 2) Q) (hD : D.accepts = primes) :
    ∃ (p : ℕ) (x y z : Word), p.Prime ∧ (x ++ y ++ z).head? = some 1 ∧ value (x ++ y ++ z) = p ∧
      1 ≤ y.length ∧ y.length ≤ Fintype.card Q ∧ ¬ p ∣ 2 ^ y.length - 1 ∧
      ∀ k, x ++ copies y k ++ z ∈ D.accepts := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (2 ^ Fintype.card Q + 1)
  obtain ⟨w, head, val⟩ := binary p prime.one_le
  have long : Fintype.card Q < w.length := by
    have := value_lt w
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have acc : w ∈ D.accepts := by
    rw [hD]
    exact ⟨head, val.symm ▸ prime⟩
  obtain ⟨x, y, z, rfl, short, ne, pump⟩ := Pumping.cert D w acc long.le
  have l1 : 1 ≤ y.length := List.length_pos_iff.mpr ne
  have l2 : y.length ≤ Fintype.card Q := by
    rw [List.length_append] at short
    omega
  refine ⟨p, x, y, z, prime, head, val, l1, l2, fun dvd => ?_, pump⟩
  have pos : 2 ^ 1 ≤ 2 ^ y.length := Nat.pow_le_pow_right (by norm_num) l1
  have le : 2 ^ y.length ≤ 2 ^ Fintype.card Q := Nat.pow_le_pow_right (by norm_num) l2
  have := Nat.le_of_dvd (by omega) dvd
  omega

/-- Step 2. Repeating the piece `p` times does not change the remainder modulo `p`. -/
lemma remainder {p : ℕ} (prime : p.Prime) (x y z : Word) (val : value (x ++ y ++ z) = p)
    (nd : ¬ p ∣ 2 ^ y.length - 1) : p ∣ value (x ++ copies y p ++ z) := by
  have : Fact p.Prime := ⟨prime⟩
  have fermat : (2 : ZMod p) ^ (p * y.length) = 2 ^ y.length := by
    rw [mul_comm, pow_mul, ZMod.pow_card]
  have ne : (2 : ZMod p) ^ y.length - 1 ≠ 0 := by
    intro h
    apply nd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    simpa using h
  have hs : (s y.length p : ZMod p) = 1 := by
    apply mul_left_cancel₀ ne
    have geom := mul_geom_sum ((2 : ZMod p) ^ y.length) p
    rw [← pow_mul, mul_comm y.length p, fermat] at geom
    simpa [s] using geom
  have one : value (x ++ copies y 1 ++ z) = p := by simpa [copies] using val
  rw [← ZMod.natCast_eq_zero_iff]
  have first : ((value (x ++ copies y 1 ++ z) : ℕ) : ZMod p) = 0 := by rw [one]; simp
  rw [value_pumped] at first ⊢
  push_cast at first ⊢
  rw [pow_add, fermat, hs]
  simpa [s, pow_add] using first

/-- Step 3. The word `x y^p z` begins with 1, and its number is a multiple of `p` above `p`. -/
lemma composite {p : ℕ} (prime : p.Prime) (x y z : Word) (head : (x ++ y ++ z).head? = some 1)
    (val : value (x ++ y ++ z) = p) (ne : 1 ≤ y.length) (nd : ¬ p ∣ 2 ^ y.length - 1) :
    (x ++ copies y p ++ z).head? = some 1 ∧ p < value (x ++ copies y p ++ z) ∧
      ¬ (value (x ++ copies y p ++ z)).Prime := by
  have front (k : ℕ) : ∃ t, copies y (k + 1) = y ++ t := by
    induction k with
    | zero => exact ⟨[], by simp [copies]⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t ++ y, by rw [copies, ht, List.append_assoc]⟩
  have two := prime.two_le
  have begins : (x ++ copies y p ++ z).head? = some 1 := by
    obtain ⟨t, ht⟩ := front (p - 1)
    rw [Nat.sub_add_cancel (by omega)] at ht
    have hy : y ≠ [] := List.length_pos_iff.mp ne
    have xy : x ++ y ≠ [] := by simp [hy]
    rw [List.head?_append_of_ne_nil _ xy] at head
    rw [ht, ← List.append_assoc, List.append_assoc, List.head?_append_of_ne_nil _ xy, head]
  have larger : p < value (x ++ copies y p ++ z) := by
    have up := value_lt (x ++ y ++ z)
    have low := le_value _ begins
    have len : (x ++ y ++ z).length ≤ (x ++ copies y p ++ z).length - 1 := by
      simp only [List.length_append, length_copies]
      have : 2 * y.length ≤ p * y.length := Nat.mul_le_mul_right _ two
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) len
    omega
  refine ⟨begins, larger, fun h => ?_⟩
  rcases (Nat.dvd_prime h).mp (remainder prime x y z val nd) with e | e
  · omega
  · omega

/-- logic.finite.primes.proof. The words over `{0,1}` that begin with 1 and are the binary form of
a prime number are not a regular language. -/
theorem primes_not_regular : ¬ primes.IsRegular := by
  rintro ⟨Q, _, D, hD⟩
  obtain ⟨p, x, y, z, prime, head, val, l1, -, nd, pump⟩ := piece D hD
  have acc := pump p
  rw [hD] at acc
  exact (composite prime x y z head val l1 nd).2.2 acc.2

end Arche.Lessons.Next.N13Memory.Primes
