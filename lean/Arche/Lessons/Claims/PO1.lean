import Arche.Lessons.Next.N1Factoring.Quartic
import Mathlib

/-!
# Certificates for claims of the inquiry "polynomials" (batch PO1)
-/

namespace Arche.Lessons.Claims.PO1

open Polynomial
open Arche.Lessons.Next.N1Factoring.Quartic (Factors factors_iff)

/-- `odd-exponent`: for `n = m k` with `m > 1` odd and `k ≥ 1`, `X^k + 1` divides `X^n + 1` in `ℤ[X]`
and both factors have positive degree. -/
theorem odd_exponent (n m k : ℕ) (hn : n = m * k) (hm1 : 1 < m) (hm : Odd m) (hk : 1 ≤ k) :
    ∃ g : ℤ[X], (X ^ n + 1 : ℤ[X]) = (X ^ k + 1) * g ∧
      0 < (X ^ k + 1 : ℤ[X]).natDegree ∧ 0 < g.natDegree := by
  have hd : (X ^ k + 1 : ℤ[X]) ∣ X ^ n + 1 := by
    have := Odd.add_dvd_pow_add_pow (X ^ k : ℤ[X]) 1 hm
    rwa [one_pow, ← pow_mul, mul_comm, ← hn] at this
  obtain ⟨g, hg⟩ := hd
  have hdeg : ∀ j : ℕ, (X ^ j + 1 : ℤ[X]).natDegree = j := fun j => by
    rw [← C_1, natDegree_X_pow_add_C]
  refine ⟨g, hg, by rw [hdeg]; omega, ?_⟩
  have hnk : k < n := by rw [hn]; exact lt_mul_of_one_lt_left (by omega) hm1
  have hne : ∀ j : ℕ, 1 ≤ j → (X ^ j + 1 : ℤ[X]) ≠ 0 := fun j hj h => by
    have := hdeg j; rw [h, natDegree_zero] at this; omega
  have h1 : (X ^ k + 1 : ℤ[X]) ≠ 0 := hne k hk
  have h2 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hne n (by omega) hg
  have := congrArg natDegree hg
  rw [natDegree_mul h1 h2, hdeg, hdeg] at this
  omega

/-- `prime-values-of-powers`: if `2^n + 1` is prime with `n ≥ 1` then `n` is a power of `2`; if
`2^n - 1` is prime with `n ≥ 2` then `n` is prime. -/
theorem prime_values_of_powers :
    (∀ n : ℕ, 1 ≤ n → (2 ^ n + 1).Prime → ∃ a : ℕ, n = 2 ^ a) ∧
    (∀ n : ℕ, 2 ≤ n → (2 ^ n - 1).Prime → n.Prime) :=
  ⟨fun _ hn h => Nat.pow_of_pow_add_prime one_lt_two (by omega) h,
   fun _ hn h => (Nat.prime_of_pow_sub_one_prime (by omega) h).2⟩

/-- The number whose decimal digits are `n` ones. -/
def R (n : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate n 1)

lemma nine_R (n : ℕ) : 9 * R n = 10 ^ n - 1 := by
  have key : ∀ n, 9 * R n + 1 = 10 ^ n := by
    intro n
    induction n with
    | zero => simp [R]
    | succ n ih =>
      have h : R (n + 1) = 1 + 10 * R n := by simp [R, List.replicate_succ, Nat.ofDigits_cons]
      rw [h, pow_succ, ← ih]; ring
  have := key n
  omega

/-- `common-divisor-of-ones`: `gcd(R_m, R_n) = R_{gcd(m,n)}`. -/
theorem common_divisor_of_ones (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    Nat.gcd (R m) (R n) = R (Nat.gcd m n) := by
  have h : 9 * Nat.gcd (R m) (R n) = 9 * R (Nat.gcd m n) := by
    rw [← Nat.gcd_mul_left, nine_R, nine_R, nine_R, Nat.pow_sub_one_gcd_pow_sub_one]
  omega

set_option maxRecDepth 100000 in
/-- `landry`: the two factorisations of `2^58 + 1` and the primality of the three factors. -/
theorem landry :
    2 ^ 58 + 1 = (2 ^ 29 - 2 ^ 15 + 1) * (2 ^ 29 + 2 ^ 15 + 1) ∧
    (2 ^ 29 - 2 ^ 15 + 1) * (2 ^ 29 + 2 ^ 15 + 1) = 5 * 107367629 * 536903681 ∧
    Nat.Prime 5 ∧ Nat.Prime 107367629 ∧ Nat.Prime 536903681 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `sophie`: for `n ≥ 1`, `n^4 + 4^n` is prime only for `n = 1`. -/
theorem sophie (n : ℕ) (hn : 1 ≤ n) : (n ^ 4 + 4 ^ n).Prime ↔ n = 1 := by
  constructor
  · intro hp
    by_contra h1
    have hn2 : 2 ≤ n := by omega
    rcases Nat.even_or_odd n with he | ⟨k, hk⟩
    · have h2 : 2 ∣ n ^ 4 + 4 ^ n :=
        dvd_add (dvd_pow (even_iff_two_dvd.1 he) (by norm_num)) (dvd_pow (by norm_num) (by omega))
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
      have h16 : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn2 4
      have := Nat.one_le_pow n 4 (by norm_num)
      omega
    · have hk1 : 1 ≤ k := by omega
      have hb : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      have h4 : 4 ^ n = 4 * (2 ^ k) ^ 4 := by
        rw [hk, pow_succ, pow_mul, ← pow_mul 2, mul_comm k 4, pow_mul 2, mul_comm]
        norm_num
      have key : (n : ℤ) ^ 4 + 4 * (2 ^ k) ^ 4 =
          (((n : ℤ) - 2 ^ k) ^ 2 + (2 ^ k) ^ 2) * (((n : ℤ) + 2 ^ k) ^ 2 + (2 ^ k) ^ 2) := by ring
      have hbz : (2 : ℤ) ≤ 2 ^ k := by exact_mod_cast hb
      have hp' : Prime (((n ^ 4 + 4 ^ n : ℕ)) : ℤ) := Nat.prime_iff_prime_int.1 hp
      rw [h4] at hp'
      push_cast at hp'
      rw [key] at hp'
      have big : ∀ x : ℤ, ¬ IsUnit (x ^ 2 + (2 ^ k) ^ 2) := fun x hu => by
        have h5 : (4 : ℤ) ≤ x ^ 2 + (2 ^ k) ^ 2 := by nlinarith [sq_nonneg x]
        rcases Int.isUnit_iff.1 hu with h | h <;> omega
      rcases hp'.irreducible.isUnit_or_isUnit rfl with h | h
      · exact big _ h
      · exact big _ h
  · rintro rfl
    norm_num

lemma factors_C_mul {a : ℚ} (ha : a ≠ 0) (f : ℚ[X]) : Factors (C a * f) ↔ Factors f := by
  constructor
  · rintro ⟨g, h, dg, dh, e⟩
    refine ⟨C a⁻¹ * g, h, by rwa [natDegree_C_mul (inv_ne_zero ha)], dh, ?_⟩
    rw [mul_assoc, ← e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  · rintro ⟨g, h, dg, dh, e⟩
    exact ⟨C a * g, h, by rwa [natDegree_C_mul ha], dh, by rw [e, mul_assoc]⟩

/-- `which-seams`: for `k ≥ 1`, `k^2 Y^4 + 1` factors over `ℚ` iff `2 k` is a square. -/
theorem which_seams (k : ℕ) (hk : 1 ≤ k) :
    (∃ g h : ℚ[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ C ((k : ℚ) ^ 2) * X ^ 4 + 1 = g * h) ↔
      IsSquare (2 * k) := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have e : (C ((k : ℚ) ^ 2) * X ^ 4 + 1 : ℚ[X]) =
      C ((k : ℚ) ^ 2) * (X ^ 4 + C (((k : ℚ) ^ 2)⁻¹)) := by
    rw [mul_add, ← C_mul, mul_inv_cancel₀ (pow_ne_zero 2 hk0), C_1]
  change Factors (C ((k : ℚ) ^ 2) * X ^ 4 + 1 : ℚ[X]) ↔ _
  rw [e, factors_C_mul (pow_ne_zero 2 hk0), factors_iff, ← Rat.isSquare_natCast_iff]
  push_cast
  constructor
  · rintro (⟨s, hs⟩ | ⟨b, hb⟩)
    · have : (0 : ℚ) < ((k : ℚ) ^ 2)⁻¹ := by positivity
      nlinarith [sq_nonneg s]
    · have hb0 : b ≠ 0 := by
        rintro rfl
        have : (0 : ℚ) < ((k : ℚ) ^ 2)⁻¹ := by positivity
        rw [hb] at this
        norm_num at this
      have h1 : (k : ℚ)⁻¹ = 2 * b ^ 2 := by
        have h2 : ((k : ℚ)⁻¹) ^ 2 = (2 * b ^ 2) ^ 2 := by rw [inv_pow, hb]; ring
        exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h2
      refine ⟨b⁻¹, ?_⟩
      have : (k : ℚ) = (2 * b ^ 2)⁻¹ := by rw [← h1, inv_inv]
      rw [this]; field_simp
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hs
      linarith
    refine .inr ⟨s⁻¹, ?_⟩
    have : (k : ℚ) = s ^ 2 / 2 := by rw [sq, ← hs]; ring
    rw [this]; field_simp; ring

/-- `cubic-family`: for an integer `t`, `X^3 - t X + 1` factors over `ℚ` iff `t = 0` or `t = 2`. -/
theorem cubic_family (t : ℤ) :
    (∃ g h : ℚ[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ X ^ 3 - C (t : ℚ) * X + 1 = g * h) ↔
      t = 0 ∨ t = 2 := by
  have hdeg : (X ^ 3 - C (t : ℚ) * X + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
  have hne : (X ^ 3 - C (t : ℚ) * X + 1 : ℚ[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hdeg; omega
  constructor
  · rintro ⟨g, h, dg, dh, e⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp at dg
    have hh0 : h ≠ 0 := by rintro rfl; simp at dh
    have hsum := congrArg natDegree e
    rw [natDegree_mul hg0 hh0, hdeg] at hsum
    have lin : ∀ p : ℚ[X], p.natDegree = 1 → p ∣ (X ^ 3 - C (t : ℚ) * X + 1) →
        ∃ r : ℚ, r ^ 3 - t * r + 1 = 0 := by
      intro p hp hdvd
      have hp0 : p ≠ 0 := by rintro rfl; simp at hp
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (p := p)
        (by rw [degree_eq_natDegree hp0, hp]; rfl)
      have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hr
      exact ⟨r, by simpa using this⟩
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r ^ 3 - t * r + 1 = 0 := by
      rcases (show g.natDegree = 1 ∨ h.natDegree = 1 by omega) with hd | hd
      · exact lin g hd ⟨h, e⟩
      · exact lin h hd ⟨g, by rw [e, mul_comm]⟩
    have hmon : (X ^ 3 - C t * X + 1 : ℤ[X]).Monic := by monicity!
    have haev : aeval r (X ^ 3 - C t * X + 1 : ℤ[X]) = 0 := by
      simpa using hr
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (show IsIntegral ℤ r from ⟨_, hmon, haev⟩)
    have hz' : z ^ 3 - t * z + 1 = 0 := by
      rw [← hz] at hr
      simp only [eq_intCast] at hr
      exact_mod_cast hr
    have hu : z * (t - z ^ 2) = 1 := by linear_combination -hz'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h1 | h1
    · subst h1; right; omega
    · subst h1; left; omega
  · rintro (rfl | rfl)
    · refine ⟨X + 1, X ^ 2 - X + 1, ?_, ?_, by simp; ring⟩
      · have : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
        omega
      · have : (X ^ 2 - X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        omega
    · refine ⟨X - 1, X ^ 2 + X - 1, ?_, ?_, ?_⟩
      · have : (X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
        omega
      · have : (X ^ 2 + X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        omega
      · rw [show (C ((2 : ℤ) : ℚ) : ℚ[X]) = 2 by
          rw [Int.cast_ofNat]; rfl]
        ring

end Arche.Lessons.Claims.PO1
