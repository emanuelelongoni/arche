import Arche.Lessons.First.W8Division.Congruences
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic

/-!
# Two false rules for congruences, tests by digits, last digits, and stable endings
-/

namespace Arche.Lessons.First.W8Division.CongruenceExamples

open Congruences

/-! ### Cancelling a factor that is not zero -/

/-- `nt.division.false-cancel.witness`: the numbers `6, 2, 1, 4` refute the claim; a product of two
nonzero classes may be zero; and what is true. -/
theorem false_cancel :
    -- The counterexample.
    (¬ (2 : ℤ) ≡ 0 [ZMOD 6] ∧ (2 * 1 : ℤ) ≡ 2 * 4 [ZMOD 6] ∧ ¬ (1 : ℤ) ≡ 4 [ZMOD 6]) ∧
    (¬ ∀ m a b c : ℤ, 1 ≤ m → ¬ c ≡ 0 [ZMOD m] → c * a ≡ c * b [ZMOD m] → a ≡ b [ZMOD m]) ∧
    -- Where the argument breaks.
    ((2 * 3 : ℤ) ≡ 0 [ZMOD 6] ∧ ¬ (2 : ℤ) ≡ 0 [ZMOD 6] ∧ ¬ (3 : ℤ) ≡ 0 [ZMOD 6]) ∧
    -- What is true.
    (∀ a b : ℤ, 2 * a ≡ 2 * b [ZMOD 6] → a ≡ b [ZMOD 3]) ∧ (1 : ℤ) ≡ 4 [ZMOD 3] ∧
    (∀ p : ℕ, p.Prime → ∀ a b c : ℤ, ¬ c ≡ 0 [ZMOD p] → c * a ≡ c * b [ZMOD p] →
      a ≡ b [ZMOD p]) ∧
    (∀ c : ℤ, c ≡ 0 [ZMOD 1]) := by
  have counter : ¬ (2 : ℤ) ≡ 0 [ZMOD 6] ∧ (2 * 1 : ℤ) ≡ 2 * 4 [ZMOD 6] ∧
      ¬ (1 : ℤ) ≡ 4 [ZMOD 6] := by decide
  refine ⟨counter, fun h => counter.2.2 (h 6 1 4 2 (by norm_num) counter.1 counter.2.1),
    by decide, fun a b h => ?_, by decide, fun p hp a b c hc h => ?_, fun c => Int.modEq_one⟩
  · have g : (6 : ℤ) / (Int.gcd 2 6 : ℤ) = 3 := by decide
    have := (cancel (m := 6) (by norm_num) a b 2).1.mp h
    rwa [g] at this
  · -- A prime that does not divide `c` is coprime to `c`.
    have hcop : IsCoprime c (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
        fun hd => hc (Int.modEq_zero_iff_dvd.mpr hd)).symm
    exact ((cancel (by exact_mod_cast hp.one_lt.le) a b c).2 hcop).mp h

/-! ### Reducing exponents -/

/-- The cited theorem `grp.cosets.fermat-euler`, for an integer base. -/
theorem euler {m : ℕ} {a : ℤ} (h : IsCoprime a (m : ℤ)) : a ^ m.totient ≡ 1 [ZMOD m] := by
  have := congrArg (Units.val) (ZMod.pow_totient (ZMod.unitOfIsCoprime a h))
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfIsCoprime, Int.cast_pow,
    Int.cast_one] using this

/-- Exponents may be reduced modulo `φ(m)` if the base is coprime to `m`; first for `j ≤ i`. -/
theorem reduce_exponent {m : ℕ} {a : ℤ} (h : IsCoprime a (m : ℤ)) {i j : ℕ}
    (hij : i ≡ j [MOD m.totient]) : a ^ i ≡ a ^ j [ZMOD m] := by
  have ordered : ∀ {i j : ℕ}, j ≤ i → i ≡ j [MOD m.totient] → a ^ i ≡ a ^ j [ZMOD m] := by
    intro i j hle hij
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hij.symm
    have hi : i = j + m.totient * k := by omega
    have e : a ^ i = a ^ j * (a ^ m.totient) ^ k := by rw [hi, pow_add, pow_mul]
    rw [e]
    simpa using ((euler h).pow k).mul_left (a ^ j)
  rcases le_total j i with hle | hle
  · exact ordered hle hij
  · exact (ordered hle hij.symm).symm

/-- `nt.division.false-exponents.witness`: the numbers `m = 3`, `i = 1`, `j = 4`, `a = 2` refute the
claim, and exponents may be reduced modulo `φ(m)` if the base is coprime to `m`. -/
theorem false_exponents :
    (1 ≡ 4 [MOD 3] ∧ (2 : ℤ) ^ 4 ≡ 1 [ZMOD 3] ∧ ¬ (2 : ℤ) ^ 1 ≡ 2 ^ 4 [ZMOD 3]) ∧
    (¬ ∀ m i j : ℕ, 1 ≤ m → i ≡ j [MOD m] → ∀ a : ℤ, a ^ i ≡ a ^ j [ZMOD m]) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ a : ℤ, IsCoprime a (m : ℤ) → ∀ i j : ℕ, i ≡ j [MOD m.totient] →
      a ^ i ≡ a ^ j [ZMOD m]) ∧
    Nat.totient 3 = 2 ∧
    (∀ a : ℤ, IsCoprime a 3 → ∀ i j : ℕ, i ≡ j [MOD 2] → a ^ i ≡ a ^ j [ZMOD 3]) := by
  have counter : 1 ≡ 4 [MOD 3] ∧ (2 : ℤ) ^ 4 ≡ 1 [ZMOD 3] ∧ ¬ (2 : ℤ) ^ 1 ≡ 2 ^ 4 [ZMOD 3] := by
    decide
  have phi : Nat.totient 3 = 2 := by decide
  refine ⟨counter, fun h => counter.2.2 (h 3 1 4 (by norm_num) counter.1 2),
    fun m _ a h i j hij => reduce_exponent h hij, phi, fun a h i j hij => ?_⟩
  exact reduce_exponent (m := 3) h (by rwa [phi])

/-! ### Tests by digits -/

/-- The number with the digits `c₀, c₁, …`, taken from the right. -/
def value {k : ℕ} (c : Fin k → ℤ) : ℤ := ∑ i, c i * 10 ^ (i : ℕ)

/-- The sum of the digits. -/
def digitSum {k : ℕ} (c : Fin k → ℤ) : ℤ := ∑ i, c i

/-- The alternating sum `c₀ - c₁ + c₂ - ⋯` of the digits. -/
def alternatingSum {k : ℕ} (c : Fin k → ℤ) : ℤ := ∑ i, c i * (-1) ^ (i : ℕ)

/-- Every natural number is the value of its decimal digits. -/
theorem value_digits (n : ℕ) :
    value (fun i : Fin (Nat.digits 10 n).length => (((Nat.digits 10 n).get i : ℕ) : ℤ)) = n := by
  have general : ∀ L : List ℕ,
      value (fun i : Fin L.length => ((L.get i : ℕ) : ℤ)) = Nat.ofDigits (10 : ℤ) L := by
    intro L
    induction L with
    | nil => simp [value, Nat.ofDigits]
    | cons d L ih =>
      rw [show Nat.ofDigits (10 : ℤ) (d :: L) = d + 10 * Nat.ofDigits (10 : ℤ) L from rfl, ← ih]
      unfold value
      rw [Finset.mul_sum]
      refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
      change ((L.get i : ℕ) : ℤ) * 10 ^ ((i : ℕ) + 1) = 10 * (((L.get i : ℕ) : ℤ) * 10 ^ (i : ℕ))
      ring
  rw [general]
  exact_mod_cast congrArg (Nat.cast (R := ℤ)) (Nat.ofDigits_digits 10 n)

/-- Congruent terms have congruent sums. -/
theorem sum_modEq {k : ℕ} {m : ℤ} {f g : Fin k → ℤ} (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∑ i, f i ≡ ∑ i, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => Int.modEq_iff_dvd.mp (h i)

/-- Since `10 ≡ 1 (mod 9)`, a number is congruent to the sum of its digits modulo `9`. -/
theorem nine {k : ℕ} (c : Fin k → ℤ) : value c ≡ digitSum c [ZMOD 9] := by
  have ten : (10 : ℤ) ≡ 1 [ZMOD 9] := by decide
  unfold value digitSum
  refine sum_modEq fun i => ?_
  simpa using (ten.pow (i : ℕ)).mul_left (c i)

/-- Since `10 ≡ -1 (mod 11)`, a number is congruent to its alternating sum modulo `11`. -/
theorem eleven {k : ℕ} (c : Fin k → ℤ) : value c ≡ alternatingSum c [ZMOD 11] := by
  have ten : (10 : ℤ) ≡ -1 [ZMOD 11] := by decide
  unfold value alternatingSum
  exact sum_modEq fun i => (ten.pow (i : ℕ)).mul_left (c i)

/-- Another order of the digits does not change their sum. -/
theorem digitSum_perm {k : ℕ} (c : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    digitSum (c ∘ σ) = digitSum c := Equiv.sum_comp σ c

/-- An exchange of the neighbouring digits `u = c i` and `v = c j` changes the alternating sum by
`2(v - u)` or `-2(v - u)`, according to the sign of the place `i`. -/
theorem alternatingSum_swap {k : ℕ} (c : Fin k → ℤ) {i j : Fin k} (hij : (j : ℕ) = i + 1) :
    alternatingSum (c ∘ Equiv.swap i j) - alternatingSum c = (-1) ^ (i : ℕ) * (2 * (c j - c i)) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  unfold alternatingSum
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hne]
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hij, pow_succ]
    ring
  · rintro x ⟨hi, hj⟩
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The test modulo `11` finds every exchange of two different neighbouring digits. -/
theorem swap_found {k : ℕ} (c : Fin k → ℤ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 9) {i j : Fin k}
    (hij : (j : ℕ) = i + 1) (hne : c i ≠ c j) :
    ¬ alternatingSum (c ∘ Equiv.swap i j) ≡ alternatingSum c [ZMOD 11] := by
  intro h
  have hd := Int.modEq_iff_dvd.mp h.symm
  rw [alternatingSum_swap c hij] at hd
  have h2 : (11 : ℤ) ∣ 2 * (c j - c i) := by
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;> rw [e] at hd <;> omega
  have := hc i
  have := hc j
  omega

/-- `nt.division.eg-nines`: the general claims, for the digits of a number and for digits that are
given, and the two tests of `4271 · 386 = 1648606`. -/
theorem nines :
    -- The rules for `9` and `11`.
    (∀ (k : ℕ) (c : Fin k → ℤ), value c ≡ digitSum c [ZMOD 9] ∧
      value c ≡ alternatingSum c [ZMOD 11]) ∧
    (∀ n : ℕ, ∃ (k : ℕ) (c : Fin k → ℤ), (∀ i, 0 ≤ c i ∧ c i ≤ 9) ∧ value c = n) ∧
    -- The test with `9`.
    (value ![1, 7, 2, 4] = 4271 ∧ value ![6, 8, 3] = 386 ∧
      value ![6, 0, 6, 8, 4, 6, 1] = 1648606 ∧ value ![0, 6, 6, 8, 4, 6, 1] = 1648660) ∧
    (digitSum ![1, 7, 2, 4] = 14 ∧ (14 : ℤ) ≡ 5 [ZMOD 9] ∧
      digitSum ![6, 8, 3] = 17 ∧ (17 : ℤ) ≡ 8 [ZMOD 9] ∧ (5 * 8 : ℤ) ≡ 4 [ZMOD 9] ∧
      digitSum ![6, 0, 6, 8, 4, 6, 1] = 31 ∧ (31 : ℤ) ≡ 4 [ZMOD 9]) ∧
    (4271 * 386 : ℤ) = 1648606 ∧
    -- What the test with `9` cannot see.
    (∀ (k : ℕ) (c : Fin k → ℤ) (σ : Equiv.Perm (Fin k)), digitSum (c ∘ σ) = digitSum c) ∧
    ((4271 * 386 : ℤ) ≠ 1648660 ∧ digitSum ![0, 6, 6, 8, 4, 6, 1] = 31) ∧
    -- The test with `11`.
    (alternatingSum ![1, 7, 2, 4] = -8 ∧ (-8 : ℤ) ≡ 3 [ZMOD 11] ∧ alternatingSum ![6, 8, 3] = 1 ∧
      alternatingSum ![6, 0, 6, 8, 4, 6, 1] = 3 ∧
      alternatingSum ![0, 6, 6, 8, 4, 6, 1] = -9 ∧ (-9 : ℤ) ≡ 2 [ZMOD 11] ∧
      ¬ (2 : ℤ) ≡ 3 * 1 [ZMOD 11]) ∧
    -- Every exchange of two different neighbouring digits is found.
    (∀ (k : ℕ) (c : Fin k → ℤ) (i j : Fin k), (j : ℕ) = i + 1 →
      alternatingSum (c ∘ Equiv.swap i j) - alternatingSum c
        = (-1) ^ (i : ℕ) * (2 * (c j - c i)) ∧
      ((∀ i, 0 ≤ c i ∧ c i ≤ 9) → c i ≠ c j →
        ¬ alternatingSum (c ∘ Equiv.swap i j) ≡ alternatingSum c [ZMOD 11])) := by
  refine ⟨fun k c => ⟨nine c, eleven c⟩, fun n => ⟨_, _, fun i => ⟨by positivity, ?_⟩,
    value_digits n⟩, by simp [value, Fin.sum_univ_succ], ?_, by norm_num,
    fun k c σ => digitSum_perm c σ, by simp [digitSum, Fin.sum_univ_succ], ?_,
    fun k c i j hij => ⟨alternatingSum_swap c hij, fun hc hne => swap_found c hc hij hne⟩⟩
  · have := Nat.digits_lt_base (b := 10) (m := n) (by norm_num) (List.get_mem (Nat.digits 10 n) i)
    omega
  · decide
  · decide

/-! ### Last digits -/

/-- Part of `nt.division.eg-last-digits`: the base `7`. -/
theorem seven_power :
    Nat.totient 100 = 40 ∧ (7 : ℤ) ^ 40 ≡ 1 [ZMOD 100] ∧ (7 : ℤ) ^ 4 ≡ 1 [ZMOD 100] ∧
      (7 : ℤ) ^ 2027 ≡ 43 [ZMOD 100] ∧ 7 ^ 2027 % 100 = 43 := by
  have phi : Nat.totient 100 = 40 := by
    rw [show 100 = 2 ^ 2 * 5 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.totient_prime_pow Nat.prime_five (by norm_num)]
    norm_num
  have h40 : (7 : ℤ) ^ 40 ≡ 1 [ZMOD 100] := by
    have := euler (m := 100) (a := 7) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    rwa [phi] at this
  have h4 : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 100] := by decide
  have big : (7 : ℤ) ^ 2027 ≡ 7 ^ 27 [ZMOD 100] := by
    rw [show 2027 = 40 * 50 + 27 by norm_num, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (h40.pow 50).mul_right (7 ^ 27)
  have small : (7 : ℤ) ^ 27 ≡ 7 ^ 3 [ZMOD 100] := by
    rw [show 27 = 4 * 6 + 3 by norm_num, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (h4.pow 6).mul_right (7 ^ 3)
  have res : (7 : ℤ) ^ 2027 ≡ 43 [ZMOD 100] := (big.trans small).trans (by decide)
  refine ⟨phi, h40, h4, res, ?_⟩
  have hn : 7 ^ 2027 ≡ 43 [MOD 100] := Int.natCast_modEq_iff.mp (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using res)
  exact hn

/-- Part of `nt.division.eg-last-digits`: the base `2`. -/
theorem two_power :
    (∀ k : ℕ, 1 ≤ k → ¬ 2 ^ k ≡ 1 [MOD 100]) ∧ Nat.totient 25 = 20 ∧
      2 ^ 2027 ≡ 0 [MOD 4] ∧ 2 ^ 2027 ≡ 3 [MOD 25] ∧
      (Finset.range 100).filter (fun r => r % 25 = 3) = {3, 28, 53, 78} ∧
      (∀ r ∈ ({3, 28, 53, 78} : Finset ℕ), 4 ∣ r ↔ r = 28) ∧ 2 ^ 2027 % 100 = 28 := by
  have phi : Nat.totient 25 = 20 := by
    rw [show 25 = 5 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_five (by norm_num)]
    norm_num
  have mod4 : 2 ^ 2027 ≡ 0 [MOD 4] := by
    have : 2 ^ 2 ∣ 2 ^ 2027 := pow_dvd_pow 2 (by norm_num)
    exact Nat.modEq_zero_iff_dvd.mpr this
  have mod25 : 2 ^ 2027 ≡ 3 [MOD 25] := by
    have h20 : 2 ^ 20 ≡ 1 [MOD 25] := by
      have := Nat.ModEq.pow_totient (x := 2) (n := 25) (by norm_num)
      rwa [phi] at this
    have : 2 ^ 2027 ≡ 2 ^ 7 [MOD 25] := by
      rw [show 2027 = 20 * 101 + 7 by norm_num, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (h20.pow 101).mul_right (2 ^ 7)
    exact this.trans (by decide)
  refine ⟨fun k hk h => ?_, phi, mod4, mod25, by decide, by decide, ?_⟩
  · -- A positive power of `2` is even, and `1` is odd.
    have h2 : 2 ^ k ≡ 1 [MOD 2] := h.of_dvd (by norm_num)
    have h0 : 2 ^ k ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    exact absurd (h0.symm.trans h2) (by decide)
  · -- The two remainders determine the class modulo `100`.
    have h100 : 2 ^ 2027 ≡ 28 [MOD 4 * 25] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp
        ⟨mod4.trans (by decide), mod25.trans (by decide)⟩
    generalize 2 ^ 2027 = N at h100
    exact h100

/-- `nt.division.eg-last-digits`: both parts of the example together. -/
theorem last_digits :
    (Nat.totient 100 = 40 ∧ (7 : ℤ) ^ 40 ≡ 1 [ZMOD 100] ∧ (7 : ℤ) ^ 4 ≡ 1 [ZMOD 100] ∧
      (7 : ℤ) ^ 2027 ≡ 43 [ZMOD 100] ∧ 7 ^ 2027 % 100 = 43) ∧
    ((∀ k : ℕ, 1 ≤ k → ¬ 2 ^ k ≡ 1 [MOD 100]) ∧ Nat.totient 25 = 20 ∧
      2 ^ 2027 ≡ 0 [MOD 4] ∧ 2 ^ 2027 ≡ 3 [MOD 25] ∧
      (Finset.range 100).filter (fun r => r % 25 = 3) = {3, 28, 53, 78} ∧
      (∀ r ∈ ({3, 28, 53, 78} : Finset ℕ), 4 ∣ r ↔ r = 28) ∧ 2 ^ 2027 % 100 = 28) :=
  ⟨seven_power, two_power⟩

/-! ### Endings that squaring does not change -/

/-- Step 1. For a prime `p` and `n ≥ 1`, `pⁿ ∣ a(a-1)` if and only if `a ≡ 0` or `a ≡ 1`
modulo `pⁿ`. -/
theorem one_prime {p : ℕ} (hp : p.Prime) (n : ℕ) (a : ℤ) :
    (p : ℤ) ^ n ∣ a * (a - 1) ↔ a ≡ 0 [ZMOD (p : ℤ) ^ n] ∨ a ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have zero : a ≡ 0 [ZMOD (p : ℤ) ^ n] ↔ (p : ℤ) ^ n ∣ a := Int.modEq_zero_iff_dvd
  have one : a ≡ 1 [ZMOD (p : ℤ) ^ n] ↔ (p : ℤ) ^ n ∣ a - 1 := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
  rw [zero, one]
  constructor
  · intro h
    -- `p` does not divide both numbers, because it would divide their difference `1`.
    have notboth : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ a - 1) := fun ⟨h₁, h₂⟩ =>
      hpi.not_dvd_one (by simpa using dvd_sub h₁ h₂)
    -- The exponents of `p` add up in the product, and one of them is `0`.
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hpi] at h
    by_cases ha : (p : ℤ) ∣ a
    · have : ¬ (p : ℤ) ∣ a - 1 := fun h' => notboth ⟨ha, h'⟩
      rw [emultiplicity_eq_zero.mpr this, add_zero] at h
      exact Or.inl (pow_dvd_iff_le_emultiplicity.mpr h)
    · rw [emultiplicity_eq_zero.mpr ha, zero_add] at h
      exact Or.inr (pow_dvd_iff_le_emultiplicity.mpr h)
  · rintro (h | h)
    · exact h.mul_right _
    · exact h.mul_left _

/-- The condition for a prime power, for natural numbers. -/
theorem square_iff_prime {p : ℕ} (hp : p.Prime) (n a : ℕ) :
    a ^ 2 ≡ a [MOD p ^ n] ↔ a ≡ 0 [MOD p ^ n] ∨ a ≡ 1 [MOD p ^ n] := by
  have h := one_prime hp n (a : ℤ)
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, Int.modEq_comm,
    Int.modEq_iff_dvd]
  push_cast
  rw [← h, show (a : ℤ) ^ 2 - a = a * (a - 1) by ring]

/-- Step 2, the condition: it splits into one for `2ⁿ` and one for `5ⁿ`. -/
theorem square_iff (n a : ℕ) : a ^ 2 ≡ a [MOD 10 ^ n] ↔
    (a ≡ 0 [MOD 2 ^ n] ∨ a ≡ 1 [MOD 2 ^ n]) ∧ (a ≡ 0 [MOD 5 ^ n] ∨ a ≡ 1 [MOD 5 ^ n]) := by
  have hcop : Nat.Coprime (2 ^ n) (5 ^ n) := Nat.Coprime.pow n n (by norm_num)
  rw [show 10 ^ n = 2 ^ n * 5 ^ n by rw [← mul_pow]; norm_num, ← Nat.modEq_and_modEq_iff_modEq_mul hcop,
    square_iff_prime Nat.prime_two, square_iff_prime Nat.prime_five]

/-- Step 2, the count: the remainders modulo `2ⁿ` and `5ⁿ` give a bijection between the solutions
and the four pairs of `0` and `1`. -/
theorem four_classes {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.range (10 ^ n)).filter fun a => a ^ 2 ≡ a [MOD 10 ^ n]).card = 4 := by
  have hcop : Nat.Coprime (2 ^ n) (5 ^ n) := Nat.Coprime.pow n n (by norm_num)
  have hten : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
  -- `0` and `1` are different remainders for both moduli.
  have h2 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have h5 : 1 < 5 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have rem : ∀ M : ℕ, 1 < M → ∀ a : ℕ,
      (a ≡ 0 [MOD M] ∨ a ≡ 1 [MOD M]) ↔ a % M ∈ ({0, 1} : Finset ℕ) := fun M hM a => by
    simp [Nat.ModEq, Nat.mod_eq_of_lt hM]
  have pairs : (({0, 1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ)).card = 4 := by decide
  rw [← pairs]
  refine Finset.card_bij (fun a _ => (a % 2 ^ n, a % 5 ^ n)) ?_ ?_ ?_
  · intro a ha
    have h := (square_iff n a).mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_product.mpr ⟨(rem _ h2 a).mp h.1, (rem _ h5 a).mp h.2⟩
  · intro a ha b hb hab
    have hab' := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    rw [← hten] at hab'
    exact hab'.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  · rintro ⟨e, f⟩ hef
    obtain ⟨he, hf⟩ := Finset.mem_product.mp hef
    have small : ∀ x ∈ ({0, 1} : Finset ℕ), x ≤ 1 := by decide
    have he' : e % 2 ^ n = e := Nat.mod_eq_of_lt ((small e he).trans_lt h2)
    have hf' : f % 5 ^ n = f := Nat.mod_eq_of_lt ((small f hf).trans_lt h5)
    obtain ⟨x, hx₁, hx₂⟩ := Nat.chineseRemainder hcop e f
    have r₁ : x % 10 ^ n % 2 ^ n = e := by
      rw [Nat.mod_mod_of_dvd _ (hten ▸ Dvd.intro _ rfl)]
      exact Eq.trans hx₁ he'
    have r₂ : x % 10 ^ n % 5 ^ n = f := by
      rw [Nat.mod_mod_of_dvd _ (hten ▸ Dvd.intro_left _ rfl)]
      exact Eq.trans hx₂ hf'
    refine ⟨x % 10 ^ n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), (square_iff n _).mpr
        ⟨(rem _ h2 _).mpr (by rwa [r₁]), (rem _ h5 _).mpr (by rwa [r₂])⟩⟩, by rw [r₁, r₂]⟩

/-- `x.nt.division.endings.solution`: the answers to (a) and (b). -/
theorem endings :
    (∀ a : ℕ, a < 100 → (a ^ 2 % 100 = a % 100 ↔ a = 0 ∨ a = 1 ∨ a = 25 ∨ a = 76)) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((Finset.range (10 ^ n)).filter fun a => a ^ 2 ≡ a [MOD 10 ^ n]).card = 4 := by
  refine ⟨fun a ha => ?_, fun n hn => four_classes hn⟩
  -- Step 3. The four numbers have the four pairs of remainders modulo `4` and `25`.
  have sub : ({0, 1, 25, 76} : Finset ℕ) ⊆
      (Finset.range (10 ^ 2)).filter fun a => a ^ 2 ≡ a [MOD 10 ^ 2] := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (square_iff 2 x).mpr ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  -- There are no others, because there are exactly four classes.
  have all := Finset.eq_of_subset_of_card_le sub
    ((four_classes (n := 2) (by norm_num)).le.trans (by decide))
  have h := Finset.ext_iff.mp all a
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range] at h
  rw [h]
  exact ⟨fun e => ⟨by omega, e⟩, fun e => e.2⟩

end Arche.Lessons.First.W8Division.CongruenceExamples
