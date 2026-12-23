import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

namespace Arche.Lessons.Algorithms.Euclid

/-- Euclid's algorithm. The result is the last divisor together with the number of
divisions with remainder that were made: one division `a = q b + a % b` for each call
with `b ≠ 0`, and it stops as soon as the remainder is `0`. -/
def euclid (a b : ℕ) : ℕ × ℕ :=
  if h : b = 0 then (a, 0)
  else
    let r := euclid b (a % b)
    (r.1, r.2 + 1)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The number `N` of divisions. -/
def divisions (a b : ℕ) : ℕ := (euclid a b).2

lemma divisions_zero (a : ℕ) : divisions a 0 = 0 := by
  rw [divisions, euclid]; simp

lemma divisions_pos {a b : ℕ} (h : b ≠ 0) :
    divisions a b = divisions b (a % b) + 1 := by
  rw [divisions, euclid]; simp [h, divisions]

/-- The last divisor is the greatest common divisor. -/
lemma last_divisor (a b : ℕ) : (euclid a b).1 = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [euclid]
    by_cases h : b = 0
    · simp [h]
    · simp only [h, dite_false]
      rw [ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h)), Nat.gcd_comm b, ← Nat.gcd_rec,
        Nat.gcd_comm]

/-- The chain `r₀ = a`, `r₁ = b`, and `rᵢ₊₂` is the remainder of `rᵢ` by `rᵢ₊₁`. -/
def rem (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | i + 2 => rem a b i % rem a b (i + 1)

/-- After `i` divisions, `N - i` are left, and the algorithm is at `rᵢ, rᵢ₊₁`. -/
lemma divisions_rem (a b i : ℕ) (hi : i ≤ divisions a b) :
    divisions (rem a b i) (rem a b (i + 1)) + i = divisions a b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := ih (by omega)
    have h0 : rem a b (i + 1) ≠ 0 := by
      intro h0
      rw [h0, divisions_zero] at h
      omega
    rw [divisions_pos h0] at h
    change divisions (rem a b (i + 1)) (rem a b i % rem a b (i + 1)) + (i + 1) = _
    omega

/-- The divisors `r₁, …, r_N` are positive. -/
lemma rem_pos {a b i : ℕ} (hi : i < divisions a b) : 0 < rem a b (i + 1) := by
  have h := divisions_rem a b i hi.le
  rcases Nat.eq_zero_or_pos (rem a b (i + 1)) with h0 | h0
  · rw [h0, divisions_zero] at h; omega
  · exact h0

/-- `r₀ > r₁ > ⋯ > r_N`. -/
lemma rem_lt {a b : ℕ} (hab : b < a) {i : ℕ} (hi : i < divisions a b) :
    rem a b (i + 1) < rem a b i := by
  cases i with
  | zero => exact hab
  | succ i => exact Nat.mod_lt _ (rem_pos (by omega))

/-- Every quotient is at least `1`, so `rᵢ₋₁ ≥ rᵢ + rᵢ₊₁`. -/
lemma rem_add_le {a b : ℕ} (hab : b < a) {i : ℕ} (hi : i < divisions a b) :
    rem a b (i + 1) + rem a b (i + 2) ≤ rem a b i := by
  have hq : 1 ≤ rem a b i / rem a b (i + 1) :=
    (Nat.one_le_div_iff (rem_pos hi)).2 (rem_lt hab hi).le
  have hd := Nat.div_add_mod (rem a b i) (rem a b (i + 1))
  change rem a b (i + 1) + rem a b i % rem a b (i + 1) ≤ rem a b i
  nlinarith [Nat.mul_le_mul_left (rem a b (i + 1)) hq]

/-- Step 1: `r_{N-j} ≥ F_{j+2}` for `0 ≤ j ≤ N`, read from the last remainder. -/
lemma fib_le_rem {a b : ℕ} (hab : b < a) (hb : 1 ≤ b) (j : ℕ) (hj : j ≤ divisions a b) :
    Nat.fib (j + 2) ≤ rem a b (divisions a b - j) := by
  have hN : 1 ≤ divisions a b := by rw [divisions_pos (by omega)]; omega
  have last : 1 ≤ rem a b (divisions a b) := by
    have := rem_pos (a := a) (b := b) (i := divisions a b - 1) (by omega)
    rwa [Nat.sub_add_cancel hN] at this
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simpa using last
    | 1 =>
      have := rem_lt hab (i := divisions a b - 1) (by omega)
      rw [Nat.sub_add_cancel hN] at this
      change 2 ≤ _
      omega
    | j + 2 =>
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 := ih j (by omega) (by omega)
      have h := rem_add_le hab (i := divisions a b - (j + 2)) (by omega)
      rw [show divisions a b - (j + 2) + 1 = divisions a b - (j + 1) by omega,
        show divisions a b - (j + 2) + 2 = divisions a b - j by omega] at h
      rw [Nat.fib_add_two (n := j + 2)]
      change Nat.fib (j + 3) ≤ _ at h1
      change Nat.fib (j + 2) + Nat.fib (j + 3) ≤ _
      omega

/-- Step 1, part (a). -/
lemma lower {a b : ℕ} (hab : b < a) (hb : 1 ≤ b) :
    Nat.fib (divisions a b + 2) ≤ a ∧ Nat.fib (divisions a b + 1) ≤ b := by
  have hN : 1 ≤ divisions a b := by rw [divisions_pos (by omega)]; omega
  constructor
  · simpa [rem] using fib_le_rem hab hb _ le_rfl
  · have h := fib_le_rem hab hb (divisions a b - 1) (by omega)
    rwa [show divisions a b - 1 + 2 = divisions a b + 1 by omega,
      show divisions a b - (divisions a b - 1) = 1 by omega] at h

/-- Step 2: consecutive Fibonacci numbers need all the divisions. -/
lemma fib_divisions (n : ℕ) : divisions (Nat.fib (n + 3)) (Nat.fib (n + 2)) = n + 1 := by
  induction n with
  | zero =>
    change divisions 2 1 = 1
    rw [divisions_pos one_ne_zero, show 2 % 1 = 0 from rfl, divisions_zero]
  | succ n ih =>
    have hlt : Nat.fib (n + 2) < Nat.fib (n + 3) := Nat.fib_lt_fib_succ (by omega)
    have hm : Nat.fib (n + 1 + 3) % Nat.fib (n + 1 + 2) = Nat.fib (n + 2) := by
      rw [show n + 1 + 3 = n + 2 + 2 by omega, Nat.fib_add_two]
      change (Nat.fib (n + 2) + Nat.fib (n + 3)) % Nat.fib (n + 3) = _
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [divisions_pos (by change Nat.fib (n + 3) ≠ 0; omega), hm]
    exact congrArg (· + 1) ih

/-- `F_{i+1} ≥ (3/2) Fᵢ` for `i ≥ 2`. -/
lemma three_halves (i : ℕ) (hi : 2 ≤ i) : 3 * Nat.fib i ≤ 2 * Nat.fib (i + 1) := by
  obtain rfl | h3 := hi.eq_or_lt
  · decide
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    have e1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have e2 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have mono : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
    omega

/-- Step 3: `F_{5c+2} ≥ 10^c`. -/
lemma ten_pow_le (c : ℕ) : 10 ^ c ≤ Nat.fib (5 * c + 2) := by
  induction c with
  | zero => decide
  | succ c ih =>
    have h := three_halves (5 * c + 2) (by omega)
    have five : Nat.fib (5 * c + 2 + 5)
        = 5 * Nat.fib (5 * c + 2 + 1) + 3 * Nat.fib (5 * c + 2) := by
      have e (k : ℕ) : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have a1 := e (5 * c + 2)
      have a2 := e (5 * c + 2 + 1)
      have a3 := e (5 * c + 2 + 2)
      have a4 := e (5 * c + 2 + 3)
      norm_num [add_assoc] at a1 a2 a3 a4 ⊢
      omega
    rw [show 5 * (c + 1) + 2 = 5 * c + 2 + 5 by ring, five, pow_succ]
    omega

/-- comb.algorithms.euclid.proof. For `a > b ≥ 1` the last divisor is the greatest common
divisor and (a) holds; (b) the Fibonacci pair needs exactly `N` divisions, and it is the
smallest pair that does, in both entries; (c) at most five divisions for each decimal digit
of `b`. -/
theorem euclid_divisions :
    (∀ a b : ℕ, 1 ≤ b → b < a →
      (euclid a b).1 = Nat.gcd a b ∧
      Nat.fib ((euclid a b).2 + 2) ≤ a ∧ Nat.fib ((euclid a b).2 + 1) ≤ b) ∧
    (∀ N : ℕ, 1 ≤ N →
      (1 ≤ Nat.fib (N + 1) ∧ Nat.fib (N + 1) < Nat.fib (N + 2)) ∧
      (euclid (Nat.fib (N + 2)) (Nat.fib (N + 1))).2 = N ∧
      ∀ a b : ℕ, 1 ≤ b → b < a → (euclid a b).2 = N →
        Nat.fib (N + 2) ≤ a ∧ Nat.fib (N + 1) ≤ b) ∧
    (∀ a b : ℕ, 1 ≤ b → b < a → (euclid a b).2 ≤ 5 * (Nat.digits 10 b).length) := by
  refine ⟨fun a b hb hab => ⟨last_divisor a b, lower hab hb⟩, fun N hN => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    refine ⟨⟨Nat.fib_pos.2 (by omega), Nat.fib_lt_fib_succ (by omega)⟩,
      fib_divisions n, ?_⟩
    rintro a b hb hab h
    have := lower hab hb
    rwa [divisions, h] at this
  · intro a b hb hab
    by_contra hc
    have h1 : Nat.fib (5 * (Nat.digits 10 b).length + 2) ≤ Nat.fib ((euclid a b).2 + 1) :=
      Nat.fib_mono (by omega)
    have h2 := (lower hab hb).2
    have h3 := ten_pow_le (Nat.digits 10 b).length
    have h4 : b < 10 ^ (Nat.digits 10 b).length := Nat.lt_base_pow_length_digits (by norm_num)
    exact absurd h4 (not_lt.2 (h3.trans (h1.trans h2)))

end Arche.Lessons.Algorithms.Euclid
