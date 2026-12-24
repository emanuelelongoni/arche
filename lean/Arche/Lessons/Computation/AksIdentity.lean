import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
Certificate for `nt.computation.aks-identity`: the identity `(X + a) ^ n = X ^ n + a` modulo `n`
holds for primes and fails for composite numbers when `a` is coprime to `n`.
-/

namespace Arche.Lessons.Computation.AksIdentity

open Polynomial

/-- Step 1. `nt.computation.aks-identity.proof`, part (a). The coefficients are compared: the middle
ones are divisible by `n`, and the constant one is `a ^ n = a`. -/
theorem identity_prime {n : ℕ} (hn : n.Prime) (a : ℤ) :
    ((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n = X ^ n + C (a : ZMod n) := by
  have : Fact n.Prime := ⟨hn⟩
  ext i
  rw [coeff_X_add_C_pow, coeff_add, coeff_X_pow, coeff_C]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hn.ne_zero.symm, ZMod.pow_card]
  · rcases lt_trichotomy i n with h | rfl | h
    · have middle : ((n.choose i : ℕ) : ZMod n) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (hn.dvd_choose_self hi.ne' h)
      simp [middle, h.ne, hi.ne']
    · simp [hi.ne']
    · simp [Nat.choose_eq_zero_of_lt h, h.ne', hi.ne']

/-- Step 2. If `q ^ k` is the largest power of the prime factor `q` that divides `n`, then `q ^ k`
does not divide `n.choose q`. -/
theorem step_two {n q k : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (max : ¬ q ^ (k + 1) ∣ n) : ¬ q ^ k ∣ n.choose q := by
  obtain ⟨c, rfl⟩ := hqn
  have hle : q ≤ q * c := Nat.le_of_dvd hn (dvd_mul_right _ _)
  -- the first formula for the binomial coefficient, multiplied by `q`
  have first : (q * c).choose q = c * (q * c - 1).choose (q - 1) := by
    have h := Nat.add_one_mul_choose_eq (q * c - 1) (q - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hq.one_le] at h
    refine Nat.eq_of_mul_eq_mul_right hq.pos ?_
    rw [← h]
    ring
  -- the second formula
  have second : (q - 1).factorial * (q * c - 1).choose (q - 1)
      = ∏ i ∈ Finset.range (q - 1), (q * c - 1 - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have free : ¬ q ∣ (q * c - 1).choose (q - 1) := by
    intro h
    have h' := second ▸ dvd_mul_of_dvd_right h (q - 1).factorial
    obtain ⟨i, hi, hd⟩ := (hq.prime.dvd_finsetProd_iff _).1 h'
    rw [Finset.mem_range] at hi
    have : q ∣ i + 1 := by
      have := (Nat.dvd_sub (dvd_mul_right q c) hd)
      rwa [show q * c - (q * c - 1 - i) = i + 1 by omega] at this
    have := Nat.le_of_dvd (Nat.succ_pos i) this
    omega
  intro h
  rw [first] at h
  have hc : q ^ k ∣ c := (Nat.Coprime.pow_left k ((hq.coprime_iff_not_dvd).2 free)).dvd_of_dvd_mul_right h
  exact max (by rw [pow_succ']; exact mul_dvd_mul_left q hc)

/-- Step 3. For a composite `n` and `a` coprime to `n`, the coefficients of `X ^ q` differ, for
every prime factor `q` of `n`. -/
theorem step_three {n : ℕ} (hn : 2 ≤ n) (composite : ¬ n.Prime) {a : ℤ} (ha : Int.gcd a n = 1)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    (((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n).coeff q ≠ (X ^ n + C (a : ZMod n)).coeff q := by
  have hlt : q < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqn) fun h => composite (h ▸ hq)
  have right : ((X : (ZMod n)[X]) ^ n + C (a : ZMod n)).coeff q = 0 := by
    rw [coeff_add, coeff_X_pow, coeff_C, ite_eq_right hlt.ne, ite_eq_right hq.ne_zero, add_zero]
  rw [right, coeff_X_add_C_pow]
  intro h
  have divides : (n : ℤ) ∣ a ^ (n - q) * (n.choose q : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  -- the largest power of `q` in `n`
  obtain ⟨k, c, hc, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have power_dvd : q ^ k ∣ n := ⟨c, hk⟩
  have max : ¬ q ^ (k + 1) ∣ n := by
    rintro ⟨w, hw⟩
    refine hc ⟨w, Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos k) ?_⟩
    rw [← hk, hw, pow_succ, mul_assoc]
  have coprime : IsCoprime ((q ^ k : ℕ) : ℤ) (a ^ (n - q)) := by
    have h1 : IsCoprime (n : ℤ) a := (Int.isCoprime_iff_gcd_eq_one.2 ha).symm
    exact (h1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.2 power_dvd)).pow_right
  have : ((q ^ k : ℕ) : ℤ) ∣ (n.choose q : ℤ) :=
    coprime.dvd_of_dvd_mul_left ((Int.natCast_dvd_natCast.2 power_dvd).trans divides)
  exact step_two (by omega) hq hqn max (Int.natCast_dvd_natCast.1 this)

/-- `nt.computation.aks-identity.proof`, part (b). -/
theorem identity_composite {n : ℕ} (hn : 2 ≤ n) (composite : ¬ n.Prime) {a : ℤ}
    (ha : Int.gcd a n = 1) :
    ((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n ≠ X ^ n + C (a : ZMod n) := by
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact fun h => step_three hn composite ha hq hqn (congrArg (fun f => f.coeff q) h)

/-- `nt.computation.aks-identity.proof`: both parts, and the test with one `a` coprime to `n`. -/
theorem aks_identity (n : ℕ) (hn : 2 ≤ n) :
    (n.Prime → ∀ a : ℤ, ((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n = X ^ n + C (a : ZMod n)) ∧
    (¬ n.Prime → ∀ a : ℤ, Int.gcd a n = 1 →
      ((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n ≠ X ^ n + C (a : ZMod n)) ∧
    (∀ a : ℤ, Int.gcd a n = 1 →
      (n.Prime ↔ ((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n = X ^ n + C (a : ZMod n))) :=
  ⟨fun h a => identity_prime h a, fun h _ ha => identity_composite hn h ha, fun a ha =>
    ⟨fun h => identity_prime h a, fun h => by_contra fun hc => identity_composite hn hc ha h⟩⟩

end Arche.Lessons.Computation.AksIdentity
