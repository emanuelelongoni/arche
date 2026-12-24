import Mathlib
import Arche.Lessons.ArithmeticFunctions.Multiplicative

namespace Arche.Lessons.ArithmeticFunctions.Liouville
open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Arche.Lessons.ArithmeticFunctions.Multiplicative

lemma signs : liouville 1 = 1 ∧ ∀ m n : ℕ, liouville (m*n) = liouville m * liouville n := by
  refine ⟨by simp [liouville_apply], fun m n => ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [liouville_apply (mul_ne_zero hm hn), cardFactors_mul hm hn, pow_add,
    liouville_apply hm, liouville_apply hn]

def S : ArithmeticFunction ℤ := liouville * ↑zeta

lemma mult : S.IsMultiplicative :=
  convolution ⟨signs.1,fun {_ _} _ => signs.2 ..⟩ isMultiplicative_zeta.natCast

lemma value (n : ℕ) : S n = ∑ d ∈ n.divisors, liouville d := coe_mul_zeta_apply

lemma alternating (k : ℕ) :
    ∑ j ∈ range (k+1), (-1 : ℤ)^j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    rcases Nat.even_or_odd k with h|h
    · simp [h.neg_one_pow, h, Nat.even_add_one]
    · simp [h.neg_one_pow, h, Nat.not_even_iff_odd.mpr h]

lemma atPower {p : ℕ} (hp : p.Prime) (k : ℕ) :
    S (p^k) = if Even k then 1 else 0 := by
  rw [value, Nat.divisors_prime_pow hp, sum_map, ← alternating]
  refine sum_congr rfl fun j _ => ?_
  change liouville (p^j) = _
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply, hp.primeFactorsList_pow,
    List.length_replicate]

/-- nt.functions.liouville-square.proof, multiply the alternating sums. -/
theorem squareSum {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  rw [← value, expand mult hn]
  split_ifs with hs
  · apply prod_eq_one
    intro p hp
    rw [atPower (Nat.prime_of_mem_primeFactors hp), ite_eq_left
      (Nat.isSquare_iff_even_factorization.mp hs p (Nat.prime_of_mem_primeFactors hp))]
  · rw [Nat.isSquare_iff_even_factorization] at hs
    push Not at hs
    obtain ⟨p,hp,hk⟩ := hs
    have mem : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by
      intro e
      apply Nat.not_even_iff_odd.mpr hk
      change n.factorization p = 0 at e
      rw [e]; exact ⟨0,rfl⟩)
    apply prod_eq_zero mem
    rw [atPower hp, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

end Arche.Lessons.ArithmeticFunctions.Liouville
