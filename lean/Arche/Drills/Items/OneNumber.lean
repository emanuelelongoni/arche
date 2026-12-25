import Arche.Developments.OneNumber.Claim1
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Drills.Items.OneNumber

/-!
Certificates for the drills of `library/drills/dev.cat.pairing.cantor.one-number-two-answers.yaml`.

`cantor m n` is `((m + n)² + 3m + n)/2` for natural numbers `m`, `n` (the division leaves no remainder),
`triangle d` is `d(d + 1)/2`, and `powers m n` is `2^m 3^n`.
-/

open Arche.Lessons.Category.PairingSchemes (cantor triangle powers cantorScheme powersFaithful)
open Arche.Developments.OneNumber.Claim1 (cantor_eq cantor_inj triangle_succ)

/-- Drill `code-and-back`. The four numbers; the pair with the number 23 is `(2, 4)` and no other. Also
the formula of the explanation, and that the division by 2 is exact. -/
theorem code_and_back :
    cantor 5 2 = 33 ∧ cantor 0 7 = 28 ∧
    (∀ m n, cantor m n = 23 ↔ m = 2 ∧ n = 4) ∧
    (∀ m n, 2 * cantor m n = (m + n) ^ 2 + 3 * m + n) ∧
    (∀ m n, cantor m n = triangle (m + n) + m) ∧ triangle 6 = 21 ∧ triangle 7 = 28 ∧
    ∀ N, ∃! p : ℕ × ℕ, cantor p.1 p.2 = N := by
  refine ⟨by decide, by decide, fun m n => ⟨fun h => ?_, ?_⟩, cantorScheme.1, cantor_eq, by decide,
    by decide, cantorScheme.2.2.1⟩
  · exact cantor_inj (h.trans (by decide : 23 = cantor 2 4))
  · rintro ⟨rfl, rfl⟩
    decide

/-- Drill `one-further`. For `n ≥ 1` the pair `(m + 1, n - 1)` has the number `c(m, n) + 1`, and no other
pair has it. The three other options are wrong for all `m` and all `n ≥ 1`, and the example `(0, 1)` of the
notes shows it. For `n = 0` the next pair is `(0, m + 1)`. -/
theorem one_further :
    (∀ m n, 1 ≤ n → ∀ m' n', cantor m' n' = cantor m n + 1 ↔ m' = m + 1 ∧ n' = n - 1) ∧
    (∀ m n, 1 ≤ n → cantor m (n + 1) ≠ cantor m n + 1 ∧ cantor (m + 1) n ≠ cantor m n + 1 ∧
      cantor (m + 1) (n + 1) ≠ cantor m n + 1) ∧
    (cantor 0 1 + 1 = 2 ∧ cantor 0 2 = 3 ∧ cantor 1 1 = 4 ∧ cantor 1 2 = 7) ∧
    ∀ m, cantor 0 (m + 1) = cantor m 0 + 1 := by
  have key (m n : ℕ) (hn : 1 ≤ n) (m' n' : ℕ) :
      cantor m' n' = cantor m n + 1 ↔ m' = m + 1 ∧ n' = n - 1 := by
    have e : cantor (m + 1) (n - 1) = cantor m n + 1 := by
      rw [cantor_eq, cantor_eq, show m + 1 + (n - 1) = m + n by omega, add_assoc]
    rw [← e]
    exact ⟨cantor_inj, by rintro ⟨rfl, rfl⟩; rfl⟩
  refine ⟨key, fun m n hn => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, by decide, fun m => ?_⟩
  · have := (key m n hn _ _).1 h
    omega
  · have := (key m n hn _ _).1 h
    omega
  · have := (key m n hn _ _).1 h
    omega
  · rw [cantor_eq, cantor_eq, zero_add, triangle_succ]
    rfl

/-- A rule gives different numbers to different pairs. -/
def TellsApart (r : ℕ → ℕ → ℕ) : Prop := ∀ m n m' n', r m n = r m' n' → m = m' ∧ n = n'

/-- Drill `tell-pairs-apart`. The second and the fourth rule give different numbers to different pairs,
and each of the others gives the same number to the two pairs in the notes. The last two clauses are the
ways of the explanation: the exponent of 2 in `2^m (2n + 1)` is `m`, and `(m + n)² + m` lies between two
squares. -/
theorem tell_pairs_apart :
    ¬ TellsApart (fun m n => 2 ^ m * 4 ^ n) ∧
    TellsApart (fun m n => 2 ^ m * (2 * n + 1)) ∧
    ¬ TellsApart (fun m n => 10 ^ m + n) ∧
    TellsApart (fun m n => (m + n) ^ 2 + m) ∧
    ¬ TellsApart (fun m n => m ^ 2 + n ^ 2) ∧
    (2 ^ 2 * 4 ^ 0 = 2 ^ 0 * 4 ^ 1 ∧ 10 ^ 1 + 0 = 10 ^ 0 + 9 ∧ 0 ^ 2 + 1 ^ 2 = 1 ^ 2 + 0 ^ 2) ∧
    (∀ m n k, 2 ^ k ∣ 2 ^ m * (2 * n + 1) ↔ k ≤ m) ∧
    (∀ m n, (m + n) ^ 2 ≤ (m + n) ^ 2 + m ∧ (m + n) ^ 2 + m < (m + n + 1) ^ 2) := by
  have exponent (m n k : ℕ) : 2 ^ k ∣ 2 ^ m * (2 * n + 1) ↔ k ≤ m := by
    refine ⟨fun h => ?_, fun h => (pow_dvd_pow 2 h).mul_right _⟩
    have odd : Nat.Coprime (2 ^ k) (2 * n + 1) := Nat.Coprime.pow_left k (by simp)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).1 (odd.dvd_of_dvd_mul_right h)
  have squares (m n : ℕ) :
      (m + n) ^ 2 ≤ (m + n) ^ 2 + m ∧ (m + n) ^ 2 + m < (m + n + 1) ^ 2 := by
    have : (m + n + 1) ^ 2 = (m + n) ^ 2 + 2 * (m + n) + 1 := by ring
    omega
  refine ⟨fun h => ?_, fun m n m' n' h => ?_, fun h => ?_, fun m n m' n' h => ?_, fun h => ?_,
    by decide, exponent, squares⟩
  · exact absurd (h 2 0 0 1 rfl) (by decide)
  · have h : 2 ^ m * (2 * n + 1) = 2 ^ m' * (2 * n' + 1) := h
    have e : m = m' := le_antisymm
      ((exponent m' n' m).1 (h ▸ (exponent m n m).2 le_rfl))
      ((exponent m n m').1 (h ▸ (exponent m' n' m').2 le_rfl))
    subst e
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) h
    omega
  · exact absurd (h 1 0 0 9 rfl) (by decide)
  · have h : (m + n) ^ 2 + m = (m' + n') ^ 2 + m' := h
    have a : m + n < m' + n' + 1 :=
      lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by have := squares m n; have := squares m' n'; omega)
    have b : m' + n' < m + n + 1 :=
      lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by have := squares m n; have := squares m' n'; omega)
    have c : m + n = m' + n' := by omega
    rw [c] at h
    omega
  · exact absurd (h 0 1 1 0 rfl) (by decide)

/-- Drill `compute-with-codes`. The four numbers, for whatever pair has the given code, and the pairs of
the explanation. -/
theorem compute_with_codes :
    (∀ m n, powers m n = 108 → m * n = 6) ∧
    (∀ m n, powers m n = 12 → powers n m = 18) ∧
    (∀ m n, powers m n = 6 → powers (m + n) (m * n) = 12) ∧
    powers 2 2 = 36 ∧
    (powers 2 3 = 108 ∧ powers 2 1 = 12 ∧ powers 1 1 = 6) ∧
    ∀ m n m' n', powers m n = powers m' n' → m = m' ∧ n = n' := by
  refine ⟨fun m n h => ?_, fun m n h => ?_, fun m n h => ?_, by decide, by decide, powersFaithful⟩
  · obtain ⟨rfl, rfl⟩ := powersFaithful m n 2 3 h
    rfl
  · obtain ⟨rfl, rfl⟩ := powersFaithful m n 2 1 h
    rfl
  · obtain ⟨rfl, rfl⟩ := powersFaithful m n 1 1 h
    rfl

/-- The exchange `w(x, y) = (y, x)`. -/
def w (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

/-- `(a × b)(x, y) = (a(x), b(y))`. -/
def times (a b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a p.1, b p.2)

/-- Drill `act-and-exchange`. The first and the fourth function are equal to `w ∘ (f × g)` for all `f` and
`g`, and each of the three others is not for some `f` and `g`. The last clause gives the values of the
explanation. -/
theorem act_and_exchange :
    (∀ f g, times g f ∘ w = w ∘ times f g) ∧
    (¬ ∀ f g, times f g ∘ w = w ∘ times f g) ∧
    (¬ ∀ f g, w ∘ times g f = w ∘ times f g) ∧
    (∀ f g : ℝ → ℝ, (fun p : ℝ × ℝ => (g p.2, f p.1)) = w ∘ times f g) ∧
    (¬ ∀ f g, w ∘ times g f ∘ w = w ∘ times f g) ∧
    (∀ (f g : ℝ → ℝ) (x y : ℝ), (w ∘ times f g) (x, y) = (g y, f x) ∧
      (times f g ∘ w) (x, y) = (f y, g x) ∧ (w ∘ times g f) (x, y) = (f y, g x) ∧
      (w ∘ times g f ∘ w) (x, y) = (f x, g y)) := by
  refine ⟨fun _ _ => rfl, fun h => ?_, fun h => ?_, fun _ _ => rfl, fun h => ?_,
    fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  all_goals
    have := congrArg Prod.fst (congrFun (h (fun _ => 0) (fun _ => 1)) (0, 0))
    exact zero_ne_one this

/-- Drill `pair-or-code`. The second and the fourth statement hold for all `m` and `n`, and the three
others fail at the pairs in the notes. Also the values in the explanation, and that with both codes
different pairs get different numbers. -/
theorem pair_or_code :
    (¬ ∀ m n, Even (cantor m n) ↔ Even (powers m n)) ∧
    (∀ m n, cantor m n = cantor n m ↔ powers m n = powers n m) ∧
    (¬ ∀ m n, 6 ≤ cantor m n ↔ 6 ≤ powers m n) ∧
    (∀ m n, cantor m n < cantor (m + 1) n ∧ powers m n < powers (m + 1) n) ∧
    (¬ ∀ m n, cantor n m < cantor m n ↔ powers n m < powers m n) ∧
    (∀ m n, (cantor m n = cantor n m ↔ m = n) ∧ (powers m n = powers n m ↔ m = n)) ∧
    (cantor 0 0 = 0 ∧ powers 0 0 = 1 ∧ cantor 0 2 = 3 ∧ powers 0 2 = 9 ∧
      cantor 1 0 = 2 ∧ cantor 0 1 = 1 ∧ powers 1 0 = 2 ∧ powers 0 1 = 3) ∧
    (∀ m n m' n', cantor m n = cantor m' n' → m = m' ∧ n = n') ∧
    (∀ m n m' n', powers m n = powers m' n' → m = m' ∧ n = n') := by
  have same (m n : ℕ) : (cantor m n = cantor n m ↔ m = n) ∧ (powers m n = powers n m ↔ m = n) :=
    ⟨⟨fun h => (cantor_inj h).1, by rintro rfl; rfl⟩,
      ⟨fun h => (powersFaithful _ _ _ _ h).1, by rintro rfl; rfl⟩⟩
  refine ⟨fun h => absurd (h 0 0) (by decide), fun m n => (same m n).1.trans (same m n).2.symm,
    fun h => absurd (h 0 2) (by decide), fun m n => ⟨?_, ?_⟩, fun h => absurd (h 1 0) (by decide),
    same, by decide, fun _ _ _ _ => cantor_inj, powersFaithful⟩
  · rw [cantor_eq, cantor_eq, show m + 1 + n = m + n + 1 by omega, triangle_succ]
    omega
  · have : 0 < 2 ^ m * 3 ^ n := by positivity
    unfold powers
    rw [pow_succ]
    linarith

/-- `o` is the code of `(x, y)`: a number from 0 to 34 that leaves the remainders `x` modulo 5 and `y`
modulo 7. -/
def IsCode (o x y : ℕ) : Prop := o < 35 ∧ o % 5 = x ∧ o % 7 = y

/-- Drill `add-the-codes`. Each pair of remainders has exactly one code. The code of `(3, 4)` is 18, and
the pairs with the codes 20 and 30, added and multiplied entry by entry, have the codes 15 and 5. The
clause before the last says that one may always compute with the codes themselves, modulo 35. -/
theorem add_the_codes :
    (∀ x < 5, ∀ y < 7, ∃! o, IsCode o x y) ∧
    (∀ o, IsCode o 3 4 ↔ o = 18) ∧
    (∀ x y x' y', IsCode 20 x y → IsCode 30 x' y' →
      (∀ o, IsCode o ((x + x') % 5) ((y + y') % 7) ↔ o = 15) ∧
      ∀ o, IsCode o ((x * x') % 5) ((y * y') % 7) ↔ o = 5) ∧
    (∀ o o' x y x' y', IsCode o x y → IsCode o' x' y' →
      IsCode ((o + o') % 35) ((x + x') % 5) ((y + y') % 7) ∧
      IsCode ((o * o') % 35) ((x * x') % 5) ((y * y') % 7)) ∧
    (18 = 3 * 5 + 3 ∧ 18 = 2 * 7 + 4 ∧ (20 + 30) % 35 = 15 ∧ 20 * 30 = 17 * 35 + 5) := by
  refine ⟨fun x hx y hy => ⟨(21 * x + 15 * y) % 35, ?_, ?_⟩, fun o => ?_, ?_, ?_, by decide⟩
  · unfold IsCode
    omega
  · rintro o ⟨h, h1, h2⟩
    omega
  · unfold IsCode
    omega
  · rintro x y x' y' ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    unfold IsCode
    constructor <;> intro o <;> omega
  · rintro o o' x y x' y' ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    refine ⟨⟨Nat.mod_lt _ (by decide), ?_, ?_⟩, ⟨Nat.mod_lt _ (by decide), ?_, ?_⟩⟩
    · rw [Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod]
    · rw [Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod]
    · rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod]
    · rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod]

end Arche.Drills.Items.OneNumber
