import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Decryption with inverse exponents, and its failure modulo 9

Certifies `nt.computation.rsa.proof` and `nt.computation.false-square-modulus.witness`.
-/

namespace Arche.Lessons.Computation.Rsa

/-- Step 1: the congruence modulo one prime. Either the prime divides `m`, or Fermat's theorem
removes the multiple of `p - 1` from the exponent. -/
lemma onePrime {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (h : e ≡ 1 [MOD p - 1]) (m : ℤ) :
    m ^ e ≡ m [ZMOD p] := by
  by_cases hm : (p : ℤ) ∣ m
  · have h1 : m ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd).2 hm
    have h2 : m ^ e ≡ 0 [ZMOD p] :=
      (Int.modEq_zero_iff_dvd).2 (dvd_pow hm (by omega))
    exact h2.trans h1.symm
  · obtain ⟨k, hk⟩ : p - 1 ∣ e - 1 := (Nat.modEq_iff_dvd' he).1 h.symm
    have hek : e = (p - 1) * k + 1 := by omega
    have hcop : IsCoprime m (p : ℤ) :=
      ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hm).symm
    have fermat : m ^ (p - 1) ≡ 1 [ZMOD p] := Int.ModEq.pow_card_sub_one_eq_one hp hcop
    calc m ^ e = (m ^ (p - 1)) ^ k * m := by rw [hek, pow_succ, pow_mul]
      _ ≡ 1 ^ k * m [ZMOD p] := (fermat.pow k).mul_right m
      _ = m := by simp

/-- Step 2: the two congruences are joined modulo `p * q`. -/
lemma twoPrimes {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (he : 1 ≤ e)
    (h1 : e ≡ 1 [MOD p - 1]) (h2 : e ≡ 1 [MOD q - 1]) (m : ℤ) :
    m ^ e ≡ m [ZMOD ((p * q : ℕ) : ℤ)] := by
  have hpq : (p : ℤ).natAbs.Coprime (q : ℤ).natAbs := by
    simpa using (Nat.coprime_primes hp hq).2 hne
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul hpq).1 ⟨onePrime hp he h1 m, onePrime hq he h2 m⟩

/-- Step 3: a relation `c d + k M = 1`, with `d` made positive, gives the exponent. -/
lemma exponentExists {c M : ℕ} (hM : 1 ≤ M) (h : c.Coprime M) :
    ∃ d : ℕ, 1 ≤ d ∧ c * d ≡ 1 [MOD M] := by
  obtain ⟨d, k, hdk⟩ := Nat.isCoprime_iff_coprime.2 h
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hpos : 1 ≤ d + (|d| + 1) * M := by
    have h1 := neg_abs_le d
    have h2 := abs_nonneg d
    nlinarith
  refine ⟨(d + (|d| + 1) * M).toNat, by omega, ?_⟩
  rw [← Int.natCast_modEq_iff, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Nat.cast_one]
  refine (Int.modEq_iff_dvd).2 ⟨k - c * (|d| + 1), ?_⟩
  linear_combination -hdk

/-- Step 4: no prime divides both `c` and `(p - 1)(q - 1)`. -/
lemma exponentCoprime {c d a b : ℕ} (hcd : 1 ≤ c * d) (h1 : c * d ≡ 1 [MOD a])
    (h2 : c * d ≡ 1 [MOD b]) : c.Coprime (a * b) := by
  refine Nat.coprime_of_dvd fun r hr hrc hrab => ?_
  have hrcd : r ∣ c * d := hrc.mul_right d
  have hr1 : r ∣ c * d - 1 := by
    rcases (hr.dvd_mul).1 hrab with h | h
    · exact h.trans ((Nat.modEq_iff_dvd' hcd).1 h1.symm)
    · exact h.trans ((Nat.modEq_iff_dvd' hcd).1 h2.symm)
  have : r ∣ 1 := by
    have := Nat.dvd_sub hrcd hr1
    rwa [Nat.sub_sub_self hcd] at this
  exact hr.one_lt.ne' (Nat.dvd_one.1 this)

/-- Certifies `nt.computation.rsa.proof`: parts (a) and (b). -/
theorem rsa {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hc : 1 ≤ c) :
    (∀ d : ℕ, 1 ≤ d → c * d ≡ 1 [MOD p - 1] → c * d ≡ 1 [MOD q - 1] →
      ∀ m : ℤ, (m ^ c) ^ d ≡ m [ZMOD ((p * q : ℕ) : ℤ)]) ∧
    ((∃ d : ℕ, 1 ≤ d ∧ c * d ≡ 1 [MOD p - 1] ∧ c * d ≡ 1 [MOD q - 1]) ↔
      Nat.gcd c ((p - 1) * (q - 1)) = 1) := by
  refine ⟨fun d hd h1 h2 m => ?_, ⟨?_, fun h => ?_⟩⟩
  · rw [← pow_mul]
    exact twoPrimes hp hq hne (Nat.mul_pos hc hd) h1 h2 m
  · rintro ⟨d, hd, h1, h2⟩
    exact exponentCoprime (Nat.mul_pos hc hd) h1 h2
  · have hM : 1 ≤ (p - 1) * (q - 1) :=
      Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
    obtain ⟨d, hd, hcd⟩ := exponentExists hM h
    exact ⟨d, hd, hcd.of_mul_right _, hcd.of_mul_left _⟩

/-- Certifies `nt.computation.false-square-modulus.witness`: the claim for every modulus `N ≥ 2`
fails for `N = 9`, `c = d = 5` and `m = 3`. -/
theorem falseSquareModulus :
    ¬ ∀ N : ℕ, 2 ≤ N → ∀ c d : ℕ, 1 ≤ c → 1 ≤ d → c * d ≡ 1 [MOD Nat.totient N] →
      ∀ m : ℤ, (m ^ c) ^ d ≡ m [ZMOD N] := by
  intro claim
  have units : Nat.totient 9 = 6 := by decide
  have inverse : 5 * 5 ≡ 1 [MOD Nat.totient 9] := by rw [units]; decide
  have key := claim 9 (by norm_num) 5 5 (by norm_num) (by norm_num) inverse 3
  have square : (3 : ℤ) ^ 2 ≡ 0 [ZMOD 9] := by decide
  have fifth : (3 : ℤ) ^ 5 ≡ 0 [ZMOD 9] := by
    calc (3 : ℤ) ^ 5 = 3 ^ 2 * 3 ^ 3 := by norm_num
      _ ≡ 0 * 3 ^ 3 [ZMOD 9] := square.mul_right _
      _ = 0 := by norm_num
  have zero : ((3 : ℤ) ^ 5) ^ 5 ≡ 0 [ZMOD 9] := by simpa using fifth.pow 5
  have bad : (3 : ℤ) ≡ 0 [ZMOD 9] := key.symm.trans zero
  exact absurd bad (by decide)

end Arche.Lessons.Computation.Rsa
