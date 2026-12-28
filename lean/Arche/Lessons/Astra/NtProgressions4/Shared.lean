import Arche.Developments.Treatises.Primes3
import Mathlib.Data.Nat.Factorization.Basic

/-!
Tools for the two finite computations with primes. Use the sieve of the treatise once
for the whole table, and a shorter instance for the product. All cutoffs are inclusive.
-/

namespace Arche.Lessons.Astra.NtProgressions4.Shared

open Finset Arche.Developments.Treatises.Primes3

/-- Sieve up to `N` using possible divisors up to `K`. Flip the composite marks
within the cutoff, also excluding 0 and 1. -/
def primeBits (N K : ℕ) : ℕ :=
  (2 ^ (N + 1) - 1) ^^^ (marks N (small K) ||| 3)

theorem primeBits_spec {N K : ℕ} (hN : 1 ≤ N) (hK : N < (K + 1) ^ 2) (n : ℕ) :
    (primeBits N K).testBit n = true ↔ n ≤ N ∧ n.Prime := by
  have three : Nat.testBit 3 n = decide (n < 2) := Nat.testBit_two_pow_sub_one 2 n
  have comp : (marks N (small K)).testBit n = true ↔ n ≤ N ∧ 2 ≤ n ∧ ¬n.Prime := by
    rw [testBit_marks fun p => small_ge]
    refine and_congr_right fun hn => ⟨?_, ?_⟩
    · rintro ⟨d, hd, hdv, hle⟩
      have := small_ge hd
      refine ⟨by omega, fun hp => ?_⟩
      rcases hp.eq_one_or_self_of_dvd d hdv with rfl | rfl <;> omega
    · rintro ⟨h, hc⟩
      have p := Nat.minFac_prime (by omega : n ≠ 1)
      have s := Nat.minFac_sq_le_self (by omega) hc
      have k : n.minFac ≤ K :=
        Nat.lt_succ_iff.mp (lt_of_pow_lt_pow_left₀ 2 (by omega) (s.trans_lt (hn.trans_lt hK)))
      exact ⟨_, mem_small p k, n.minFac_dvd, (Nat.mul_le_mul_right _ p.two_le).trans
        (by simpa only [sq] using s)⟩
  rw [primeBits, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, three]
  by_cases a : n ≤ N
  · have b : n < N+1 := by omega
    by_cases c : 2 ≤ n
    · simp [← Bool.not_eq_true, comp, a, b, Nat.not_lt_of_le c, c]
    · have hp : ¬n.Prime := fun p => c p.two_le
      simp [hp, b, lt_of_not_ge c]
  · have b : ¬n < N+1 := by omega
    have c : ¬n < 2 := by omega
    have h : (marks N (small K)).testBit n = false := by simp [← Bool.not_eq_true, comp, a]
    simp [b, c, h, a]

/-- Mask by a last digit and count the surviving bits. -/
def tally (bits N a : ℕ) : ℕ :=
  ones (bits &&& ((comb 10 (N / 10 + 1) <<< a) &&& (2 ^ (N + 1) - 1))) (N / 24 + 1) 24

def count (N a : ℕ) := #{n ∈ Icc 1 N | n.Prime ∧ n % 10 = a}

theorem tally_spec {n K N a : ℕ} (hn : 1 ≤ n) (hk : n < (K + 1) ^ 2)
    (hN : N ≤ n) (bound : N / 24 + 1 < 2 ^ 24 - 1) (ha : a < 10) :
    tally (primeBits n K) N a = count N a := by
  rw [tally, ones_card bound, count]
  congr 1
  ext i
  simp only [mem_filter, mem_range, Nat.testBit_and, Bool.and_eq_true, primeBits_spec hn hk,
    Nat.testBit_shiftLeft, decide_eq_true_eq, testBit_comb (by decide : 0 < 10),
    Nat.testBit_two_pow_sub_one, mem_Icc]
  constructor
  · rintro ⟨_, ⟨_, h⟩, ⟨_, hd, _⟩, hi⟩
    have := h.two_le
    exact ⟨⟨by omega, by omega⟩, h, by omega⟩
  · rintro ⟨⟨_, hi⟩, h, hd⟩
    exact ⟨by omega, ⟨by omega, h⟩, ⟨by omega, by omega, by omega⟩, by omega⟩

/-! The second computation multiplies exactly, using two natural numbers for the
numerator and denominator. For short intervals take out one set bit at a time.
For long intervals multiply half-interval products, keeping the tree balanced. -/

/-- Store the index i in byte number 2^i modulo 67. These byte numbers
are distinct for the 64 indices we need, checked by `position_pow`. -/
private def offsets : ℕ → ℕ
  | 0 => 0
  | i + 1 => offsets i + (i <<< (8 * (2 ^ i % 67)))

private def position (v : ℕ) : ℕ :=
  (offsets 64 >>> (8 * (v % 67))) % 256

private theorem position_pow : ∀ i : Fin 64, position (2 ^ i.val) = i.val := by
  decide +kernel

private def positions (m w : ℕ) := {i ∈ range w | m.testBit i = true}

/-- Subtracting one changes the first 1 to 0 and the preceding zeros to ones.
The intersection therefore erases just the first 1. -/
private theorem pop {m : ℕ} (hm : m ≠ 0) (hw : m < 2 ^ 64) :
    let r := m &&& (m - 1)
    let i := position (m - r)
    i ∈ positions m 64 ∧ positions r 64 = (positions m 64).erase i := by
  obtain ⟨i, _, ⟨q, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have he : m = 2 ^ (i + 1) * q + 2 ^ i := by rw [h, pow_succ]; ring
  have ht := Nat.two_pow_pos i
  have ls : 2 ^ i < 2 ^ (i + 1) := by rw [pow_succ]; omega
  have ilt : i < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have he' : m - 1 = 2 ^ (i + 1) * q + (2 ^ i - 1) := by omega
  have pop_eq : m &&& (m - 1) = 2 ^ (i + 1) * q := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, he', he, Nat.testBit_two_pow_mul_add _ ls,
      Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul]
    by_cases hj : j < i + 1
    · simp [hj, Nat.not_le.mpr hj, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
      omega
    · simp [hj, le_of_not_gt hj]
  dsimp only
  rw [pop_eq, show m - 2 ^ (i+1) * q = 2 ^ i by omega,
    show position (2 ^ i) = i from position_pow ⟨i, ilt⟩]
  constructor
  · simp [positions, ilt, he, Nat.testBit_two_pow_mul_add _ ls]
  · ext j
    simp only [positions, mem_erase, mem_filter, mem_range, he, Nat.testBit_two_pow_mul_add _ ls,
      Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    split
    · simp only [Nat.testBit_two_pow, decide_eq_true_eq]
      omega
    · rename_i hji
      simp [le_of_not_gt hji, show j ≠ i by omega]

private def block (f : ℕ → ℕ) (m x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => if m = 0 then (1, 1) else
    let r := m &&& (m - 1)
    let p := x + position (m - r)
    let t := block f r x k
    (p * t.1, f p * t.2)

private theorem block_spec (f : ℕ → ℕ) (m x k : ℕ) (hw : m < 2 ^ 64)
    (hk : (positions m 64).card ≤ k) :
    block f m x k = ∏ i ∈ positions m 64, (x + i, f (x + i)) := by
  induction k generalizing m with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hk), prod_empty]
    rfl
  | succ k ih =>
    rw [block]
    split
    · subst m
      simp [positions]
    · rename_i h
      obtain ⟨mem, erase⟩ := pop h hw
      let r := m &&& (m - 1)
      let j := position (m - r)
      have hr : (positions r 64).card ≤ k := by
        rw [show positions r 64 = _ from erase, card_erase_of_mem mem]
        omega
      change (x+j, f (x+j)) * block f r x k = _
      rw [ih r (Nat.and_le_left.trans_lt hw) hr, show positions r 64 = _ from erase]
      exact mul_prod_erase _ (fun i => (x+i, f (x+i))) mem

/-- Multiply the factors `p / f p` at the set bits, returning the two products. -/
def gather (f : ℕ → ℕ) (m x : ℕ) : ℕ → ℕ × ℕ
  | 0 => block f (m % (2 ^ 64)) x 64
  | k + 1 =>
    let w := 64 * 2 ^ k
    let a := gather f (m % (2 ^ w)) x k
    let b := gather f (m >>> w) (x + w) k
    (a.1 * b.1, a.2 * b.2)

private theorem gather_spec (f : ℕ → ℕ) (m x k : ℕ) :
    gather f m x k = ∏ i ∈ positions m (64 * 2 ^ k), (x + i, f (x + i)) := by
  induction k generalizing m x with
  | zero =>
    have h : positions (m % (2 ^ 64)) 64 = positions m 64 := by
      ext i
      simp only [positions, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, and_self_left]
    rw [gather, block_spec _ _ _ _ (Nat.mod_lt _ (by decide)) (by
      rw [h]; simpa [positions] using card_filter_le (range 64) fun i => m.testBit i = true), h]
    simp
  | succ k ih =>
    let w := 64 * 2 ^ k
    rw [gather]
    change gather f (m % (2 ^ w)) x k * gather f (m >>> w) (x+w) k = _
    rw [ih, ih, show 64 * 2 ^ (k + 1) = w + w by unfold w; ring]
    simp only [positions, prod_filter, prod_range_add]
    congr 1
    · exact prod_congr rfl fun i hi => by
        simp [Nat.testBit_mod_two_pow, show i < w from mem_range.mp hi]
    · exact prod_congr rfl fun i _ => by simp [Nat.testBit_shiftRight, w, add_assoc]

theorem gather_primes (f : ℕ → ℕ) {N K k : ℕ} (hN : 1 ≤ N) (hK : N < (K + 1) ^ 2)
    (hw : N < 64 * 2 ^ k) :
    gather f (primeBits N K) 0 k = ∏ p ∈ Nat.primesLE N, (p, f p) := by
  have e : positions (primeBits N K) (64 * 2 ^ k) = Nat.primesLE N := by
    ext i
    simp only [positions, mem_filter, mem_range, primeBits_spec hN hK, Nat.mem_primesLE]
    exact and_iff_right_of_imp fun h => h.1.trans_lt hw
  simp only [gather_spec, e, zero_add]

end Arche.Lessons.Astra.NtProgressions4.Shared
