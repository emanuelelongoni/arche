import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Binomial
open Polynomial
noncomputable section

private def half := PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)

private lemma square : half * half = 1 + PowerSeries.X := by
  rw [half, ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℂ) + 1 / 2 = ((1 : ℕ) : ℂ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one]

/-- Collecting coefficients below n gives a polynomial identity modulo X^n. -/
private lemma trunc_square (n : ℕ) :
    X ^ n ∣ (PowerSeries.trunc n half) ^ 2 - (1 + X) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub, sub_eq_zero, sq, ← Polynomial.coeff_coe, ← Polynomial.coeff_coe (1 + X),
    Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc half half hi, square]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma evaluate (M : Module.End ℂ V) (n : ℕ) (hn : M ^ n = 0) :
    (∑ i ∈ Finset.range n, Ring.choose (1 / 2 : ℂ) i • M ^ i) ^ 2 = 1 + M := by
  obtain ⟨p, hp⟩ := trunc_square n
  have he := congrArg (aeval M) hp
  rw [map_sub, map_pow, map_add, map_one, aeval_X, map_mul, map_pow, aeval_X, hn,
    zero_mul, sub_eq_zero, aeval_def, PowerSeries.eval₂_trunc_eq_sum_range] at he
  simpa only [half, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using he

theorem m3 (M : Module.End ℂ V) (hM : IsNilpotent M) (l : ℂ) :
    (∃ S : Module.End ℂ V, S ^ 2 = l • (1 + M)) ∧
    ∀ k : ℂ, k ^ 2 = l → ∀ n : ℕ, M ^ n = 0 →
      (k • ∑ i ∈ Finset.range n, Ring.choose (1 / 2 : ℂ) i • M ^ i) ^ 2 = l • (1 + M) := by
  have formula (k : ℂ) (hk : k ^ 2 = l) (n : ℕ) (hn : M ^ n = 0) :
      (k • ∑ i ∈ Finset.range n, Ring.choose (1 / 2 : ℂ) i • M ^ i) ^ 2 = l • (1 + M) := by
    rw [_root_.smul_pow, hk, evaluate M n hn]
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq l two_pos
  obtain ⟨n, hn⟩ := hM
  exact ⟨⟨_, formula k hk n hn⟩, formula⟩

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Binomial
