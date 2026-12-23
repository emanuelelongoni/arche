import Mathlib
import Arche.Lessons.ArithmeticFunctions.Multiplicative

namespace Arche.Lessons.ArithmeticFunctions.Totient
open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Arche.Lessons.ArithmeticFunctions.Multiplicative

def Phi : ArithmeticFunction ℤ := ⟨fun n => (n.totient : ℤ), by simp⟩
def I : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩

lemma inversion : Phi = moebius * I := by
  have sums (n : ℕ) (_ : 0 < n) : ∑ d ∈ n.divisors, Phi d = I n := by
    change ∑ d ∈ n.divisors, (d.totient : ℤ) = (n : ℤ)
    exact_mod_cast Nat.sum_totient n
  ext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  simpa only [ArithmeticFunction.mul_apply, intCoe_apply, Int.cast_id] using
    (sum_eq_iff_sum_mul_moebius_eq.mp sums n hn).symm

lemma formula (n : ℕ) :
    (n.totient : ℤ) = ∑ d ∈ n.divisors, moebius d * ((n/d : ℕ) : ℤ) := by
  change Phi n = _
  rw [inversion, conv]
  rfl

lemma phiMult : Phi.IsMultiplicative := by
  have hz : (↑zeta : ArithmeticFunction ℤ).IsMultiplicative := isMultiplicative_zeta.natCast
  obtain ⟨g,hg,hm⟩ := inverse hz
  have e : moebius = g := by
    calc
      moebius = moebius * (↑zeta * g) := by rw [hg,mul_one]
      _ = g := by rw [← mul_assoc, moebius_mul_coe_zeta, one_mul]
  rw [inversion,e]
  exact convolution hm ⟨by simp [I], fun {_ _} _ => by simp [I]⟩

/-- grp.foundations.totient-multiplicative.proof-mobius-inversion, coprime products. -/
theorem multiplicative {m n : ℕ} (h : m.Coprime n) :
    (m*n).totient = m.totient * n.totient := by
  have e := phiMult.2 h
  simp only [Phi, coe_mk] at e
  exact_mod_cast e

/-- grp.foundations.totient-multiplicative.proof-mobius-inversion, only 1 and p contribute. -/
theorem primePower {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p^k).totient = p^k - p^(k-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e := formula (p^(j+1))
  rw [Nat.divisors_prime_pow hp, sum_map, sum_range_succ', sum_range_succ'] at e
  simp only [Function.Embedding.coeFn_mk] at e
  have zero (i : ℕ) : moebius (p^(i+1+1)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  simp only [zero, zero_mul, sum_const_zero, pow_zero, pow_one, moebius_apply_one,
    moebius_apply_prime hp, one_mul, neg_one_mul, Nat.div_one, zero_add] at e
  have div : p^(j+1)/p = p^j := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [div] at e
  simp only [Nat.succ_sub_one]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (Nat.le_succ j))]
  exact e.trans (by ring)

/-- grp.foundations.totient-multiplicative.proof-mobius-inversion, both product forms. -/
theorem products {n : ℕ} (hn : n ≠ 0) :
    n.totient = ∏ p ∈ n.primeFactors, p^(n.factorization p-1)*(p-1) ∧
    (n.totient : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - 1/(p : ℚ)) := by
  have prodPhi : n.totient = ∏ p ∈ n.primeFactors, (p^n.factorization p).totient := by
    have e := expand phiMult hn
    simp only [Phi, coe_mk] at e
    exact_mod_cast e
  rw [prodPhi]
  constructor
  · refine prod_congr rfl fun p hp => ?_
    have hk := exponent hp
    rw [primePower (Nat.prime_of_mem_primeFactors hp) hk, Nat.mul_sub, mul_one,
      ← pow_succ, Nat.sub_add_cancel hk]
  · have prodN : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [Nat.cast_prod, prodN, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have pp := Nat.prime_of_mem_primeFactors hp
    have hk := exponent hp
    have hq : (p : ℚ) ≠ 0 := by exact_mod_cast pp.ne_zero
    rw [primePower pp hk, Nat.cast_sub (Nat.pow_le_pow_right pp.pos (Nat.sub_le ..))]
    push_cast
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hj, Nat.succ_sub_one, pow_succ]
    field_simp


/-- grp.foundations.totient-multiplicative.proof-mobius-inversion, the three rules and uniqueness. -/
theorem rules :
    (∀ m n : ℕ, m.Coprime n → (m*n).totient = m.totient*n.totient) ∧
    (∀ p k : ℕ, p.Prime → 0 < k → (p^k).totient = p^k-p^(k-1) ∧
      (p^k).totient = p^(k-1)*(p-1)) ∧
    (∀ n : ℕ, n ≠ 0 →
      n.totient = ∏ p ∈ n.primeFactors, p^(n.factorization p-1)*(p-1) ∧
      (n.totient : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - 1/(p : ℚ))) ∧
    (∀ F : ArithmeticFunction ℕ, F.IsMultiplicative →
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → F (p^k) = p^k-p^(k-1)) →
      ∀ n : ℕ, F n = n.totient) := by
  refine ⟨fun _ _ => multiplicative, fun p k hp hk => ⟨primePower hp hk,?_⟩,
    fun _ => products, fun F hf h => ?_⟩
  · rw [primePower hp hk, Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hk]
  · let T : ArithmeticFunction ℕ := ⟨Nat.totient, by simp⟩
    have ht : T.IsMultiplicative := ⟨by change Nat.totient 1 = 1; decide, fun {_ _} => multiplicative⟩
    have e : F = T := agree hf ht fun p hp k hk =>
      (h p hp k hk).trans (primePower hp hk).symm
    rw [e]
    exact fun _ => rfl

end Arche.Lessons.ArithmeticFunctions.Totient
