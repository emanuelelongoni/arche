import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Integers
open PrimeSpectrum
abbrev X := PrimeSpectrum ℤ
def V (n : ℤ) := zeroLocus {n}
def origin : X := ⟨⊥,Ideal.isPrime_bot⟩
def atPrime (p : ℕ) [Fact p.Prime] : X :=
  ⟨Ideal.span {(p : ℤ)},(Int.ideal_span_isMaximal_of_prime p).isPrime⟩

lemma closedPoint (p : ℕ) [Fact p.Prime] : V p = {atPrime p} := by
  ext x
  rw [V,mem_zeroLocus,Set.singleton_subset_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    exact PrimeSpectrum.ext ((Int.ideal_span_isMaximal_of_prime p).eq_of_le
      x.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm
  · rintro rfl
    exact Ideal.mem_span_singleton_self _

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem irreducible_in_the_integers :
    (IsIrreducible (V 0) ∧ ¬ IsIrreducible (V 1) ∧ IsIrreducible (V 8) ∧
      ¬ IsIrreducible (V 12) ∧ IsIrreducible (V 7)) ∧
    V 0 = Set.univ ∧ V 0 = closure {origin} ∧ V 1 = ∅ ∧ V 8 = {atPrime 2} ∧
    V 12 = {atPrime 2} ∪ {atPrime 3} ∧ V 7 = {atPrime 7} ∧
    IsClosed ({atPrime 2} : Set X) ∧ IsClosed ({atPrime 3} : Set X) ∧
    ({atPrime 2} : Set X) ⊂ V 12 ∧ ({atPrime 3} : Set X) ⊂ V 12 ∧
    ∀ n : ℤ, IsClosed (V n) := by
  have z : V 0 = Set.univ := zeroLocus_singleton_zero
  have e : V 0 = closure {origin} := by
    rw [z,PrimeSpectrum.closure_singleton]
    exact zeroLocus_bot.symm
  have o : V 1 = ∅ := zeroLocus_singleton_one
  have a : V 2 = {atPrime 2} := by simpa using closedPoint 2
  have b : V 3 = {atPrime 3} := by simpa using closedPoint 3
  have c : V 7 = {atPrime 7} := by simpa using closedPoint 7
  have d : V 8 = {atPrime 2} := by
    rw [V, show (8:ℤ) = 2^3 by decide,zeroLocus_singleton_pow _ _ (by decide)]
    exact a
  have q : V 12 = {atPrime 2} ∪ {atPrime 3} := by
    rw [V, show (12:ℤ) = 2^2*3 by decide,zeroLocus_singleton_mul,
      zeroLocus_singleton_pow _ _ (by decide)]
    exact congrArg₂ (· ∪ ·) a b
  have ca : IsClosed ({atPrime 2} : Set X) := a ▸ (show IsClosed (V 2) from isClosed_zeroLocus _)
  have cb : IsClosed ({atPrime 3} : Set X) := b ▸ (show IsClosed (V 3) from isClosed_zeroLocus _)
  have n : atPrime 2 ≠ atPrime 3 := by
    intro h
    have m : (2:ℤ) ∈ (atPrime 3).asIdeal := h ▸
      (show (2:ℤ) ∈ (atPrime 2).asIdeal from Ideal.mem_span_singleton_self _)
    change (2:ℤ) ∈ Ideal.span {(3:ℤ)} at m
    rw [Ideal.mem_span_singleton] at m
    norm_num at m
  refine ⟨⟨e.symm ▸ isIrreducible_singleton.closure,?_,d.symm ▸ isIrreducible_singleton,?_,
    c.symm ▸ isIrreducible_singleton⟩,z,e,o,d,q,c,ca,cb,?_,?_,fun _ => isClosed_zeroLocus _⟩
  · rw [o]
    exact fun h => Set.not_nonempty_empty h.nonempty
  · rw [q]
    intro h
    obtain ⟨x,hx,u,v⟩ := h.2 _ _ ca.isOpen_compl cb.isOpen_compl
      ⟨atPrime 3,.inr rfl,n.symm⟩ ⟨atPrime 2,.inl rfl,n⟩
    exact hx.elim u v
  · rw [q]
    exact ⟨Set.subset_union_left,fun h => n.symm (h (.inr rfl))⟩
  · rw [q]
    exact ⟨Set.subset_union_right,fun h => n (h (.inl rfl))⟩
end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Integers
