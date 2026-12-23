import Mathlib
import Arche.Lessons.ArithmeticFunctions.Multiplicative

namespace Arche.Lessons.ArithmeticFunctions.DivisorFunctions
open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Arche.Lessons.ArithmeticFunctions.Multiplicative

def tau : ArithmeticFunction ℕ := ⟨fun n => n.divisors.card, by simp⟩
def sigma : ArithmeticFunction ℕ := ⟨fun n => ∑ d ∈ n.divisors, d, by simp⟩
def ident : ArithmeticFunction ℕ := ⟨id,rfl⟩

lemma identMult : ident.IsMultiplicative := ⟨rfl, fun {_ _} _ => rfl⟩

/-- nt.functions.divisor-functions.proof (a), identify both convolutions. -/
theorem forms : tau = zeta*zeta ∧ sigma = ident*zeta ∧
    tau.IsMultiplicative ∧ sigma.IsMultiplicative := by
  have t : tau = zeta*zeta := by
    ext n
    exact (four.1 n).symm
  have s : sigma = ident*zeta := by
    ext n
    rw [mul_comm, zeta_mul_apply]
    rfl
  exact ⟨t,s,t.symm ▸ convolution isMultiplicative_zeta isMultiplicative_zeta,
    s.symm ▸ convolution identMult isMultiplicative_zeta⟩

lemma tauMult : tau.IsMultiplicative := forms.2.2.1
lemma sigmaMult : sigma.IsMultiplicative := forms.2.2.2

lemma sigmaSum (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d := rfl

/-- nt.functions.divisor-functions.proof (b), enumerate powers and telescope. -/
theorem powers {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^k) = k+1 ∧ sigma (p^k) = ∑ i ∈ range (k+1), p^i ∧
    sigma (p^k) = (p^(k+1)-1)/(p-1) := by
  have t : tau (p^k) = k+1 := by
    change (p^k).divisors.card = _
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
  have s : sigma (p^k) = ∑ i ∈ range (k+1), p^i := by
    rw [sigmaSum, Nat.divisors_prime_pow hp, sum_map]
    rfl
  refine ⟨t,s,?_⟩
  rw [s, ← geom_sum_mul_of_one_le hp.one_le, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- nt.functions.divisor-functions.proof (c), including the empty products. -/
theorem formulas {n : ℕ} (hn : n ≠ 0) :
    tau n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ∧
    sigma n = ∏ p ∈ n.primeFactors, (p^(n.factorization p+1)-1)/(p-1) := by
  rw [expand tauMult hn, expand sigmaMult hn]
  exact ⟨prod_congr rfl fun p hp => (powers (Nat.prime_of_mem_primeFactors hp) _).1,
    prod_congr rfl fun p hp => (powers (Nat.prime_of_mem_primeFactors hp) _).2.2⟩

/-- nt.functions.divisor-functions.proof, convolutions, powers and products. -/
theorem rules :
    (tau = zeta*zeta ∧ sigma = ident*zeta ∧ tau.IsMultiplicative ∧ sigma.IsMultiplicative) ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, tau (p^k) = k+1 ∧
      sigma (p^k) = ∑ i ∈ range (k+1), p^i ∧ sigma (p^k) = (p^(k+1)-1)/(p-1)) ∧
    (∀ n : ℕ, n ≠ 0 → tau n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ∧
      sigma n = ∏ p ∈ n.primeFactors, (p^(n.factorization p+1)-1)/(p-1)) :=
  ⟨forms, fun _ => powers, fun _ => formulas⟩

end Arche.Lessons.ArithmeticFunctions.DivisorFunctions
