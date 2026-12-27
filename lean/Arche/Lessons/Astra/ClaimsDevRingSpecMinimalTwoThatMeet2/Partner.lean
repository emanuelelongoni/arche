import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Partner

open PrimeSpectrum

def regular {R : Type*} [CommRing R] (a : R) := ∀ b, a*b = 0 → b = 0

theorem certificate :
    (∀ {R : Type*} [CommRing R] (a : R), regular a →
      (∀ P ∈ minimalPrimes R, a ∉ P) ∧
      ∀ C ∈ irreducibleComponents (PrimeSpectrum R), ∃ p ∈ C, a ∉ p.asIdeal) ∧
    (regular (5 : ℤ) ∧ ¬ IsUnit (5 : ℤ) ∧
      ∃ p : PrimeSpectrum ℤ, p.asIdeal = Ideal.span {5} ∧ (5:ℤ) ∈ p.asIdeal) ∧
    (IsReduced (ℤ × ℤ) ∧ regular ((1,1) : ℤ × ℤ) ∧ ¬ IsDomain (ℤ × ℤ)) := by
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  refine ⟨?_,⟨fun b h => (mul_eq_zero.mp h).resolve_left hp.ne_zero,
    hp.not_isUnit, ⟨Ideal.span {5}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩,
    rfl, Ideal.subset_span (by simp)⟩, inferInstance, ?_, ?_⟩
  · intro R _ a h
    have reg : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_left.mpr h
    have avoid (P : Ideal R) (hP : P ∈ minimalPrimes R) (e : a ∈ P) :=
      notMem_nonZeroDivisors_of_mem_mem_minimalPrimes e hP reg
    refine ⟨avoid,?_⟩
    intro C hc
    have hv : vanishingIdeal C ∈ minimalPrimes R := by
      rw [← vanishingIdeal_irreducibleComponents]
      exact ⟨C,hc,rfl⟩
    by_contra! he
    exact avoid _ hv ((mem_vanishingIdeal C a).mpr he)
  · intro b h
    change (1:ℤ × ℤ)*b = 0 at h
    simpa using h
  · intro h
    have z : ((1,0) : ℤ × ℤ) * (0,1) = 0 := rfl
    exact (by decide : ¬ (((1,0):ℤ × ℤ) = 0 ∨ ((0,1):ℤ × ℤ) = 0)) (mul_eq_zero.mp z)

end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Partner
