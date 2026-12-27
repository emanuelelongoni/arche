import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero1.Twelve

lemma twelve {R : Type*} [CommRing R]
    (two : (Ideal.span {(2:R)}).IsMaximal) (three : (Ideal.span {(3:R)}).IsMaximal)
    (I : Ideal R) (h : I.IsPrime) :
    12 ∈ I ↔ I = Ideal.span {2} ∨ I = Ideal.span {3} := by
  constructor
  · intro e
    rw [show (12:R) = 2^2 * 3 by ring] at e
    rcases h.mem_or_mem e with a|a
    · exact .inl (two.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr
        (h.mem_of_pow_mem 2 a))).symm
    · exact .inr (three.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr a)).symm
  · rintro (rfl|rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨6, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨4, by ring⟩

lemma maximal (p : ℕ) [Fact p.Prime] (h : p ∣ 12) :
    (Ideal.span {(p : ZMod 12)}).IsMaximal := by
  have eq : Ideal.span {(p : ZMod 12)} = RingHom.ker (ZMod.castHom h (ZMod p)) := by
    ext x
    rw [Ideal.mem_span_singleton,RingHom.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨m, rfl⟩
      exact ⟨m, by push_cast; rfl⟩
  rw [eq]
  exact RingHom.ker_isMaximal_of_surjective _ (ZMod.castHom_surjective h)

abbrev L := Localization.Away (12:ℤ)

theorem certificate :
    (∀ I : Ideal (ZMod 12), I.IsPrime ↔ I = Ideal.span {2} ∨ I = Ideal.span {3}) ∧
    (Ideal.span {(2 : ZMod 12)}) ≠ Ideal.span {3} ∧
    ∀ I : Ideal ℤ, (∃ J : Ideal L, J.IsPrime ∧ J.comap (algebraMap ℤ L) = I) ↔
      I.IsPrime ∧ I ≠ Ideal.span {2} ∧ I ≠ Ideal.span {3} := by
  have a : (Ideal.span {(2 : ZMod 12)}).IsMaximal := by simpa using maximal 2 (by decide)
  have b : (Ideal.span {(3 : ZMod 12)}).IsMaximal := by simpa using maximal 3 (by decide)
  refine ⟨?_,?_,?_⟩
  · intro I
    constructor
    · intro h
      apply (twelve a b I h).mp
      rw [show (12 : ZMod 12) = 0 by decide]
      exact I.zero_mem
    · rintro (rfl|rfl)
      · exact a.isPrime
      · exact b.isPrime
  · intro e
    have m : (3:ZMod 12) ∈ Ideal.span {2} := e.symm ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton] at m
    exact (by decide : ¬ ∃ x : ZMod 12, 3 = 2*x) m
  · intro I
    have c : (Ideal.span {(2:ℤ)}).IsMaximal := by simpa using Int.ideal_span_isMaximal_of_prime 2
    have d : (Ideal.span {(3:ℤ)}).IsMaximal := by simpa using Int.ideal_span_isMaximal_of_prime 3
    let M := Submonoid.powers (12:ℤ)
    have dis (P : Ideal ℤ) (h : P.IsPrime) :
        Disjoint (M : Set ℤ) (P : Set ℤ) ↔ P ≠ Ideal.span {2} ∧ P ≠ Ideal.span {3} := by
      rw [Ideal.disjoint_powers_iff_notMem_of_isPrime, twelve c d P h, not_or]
    constructor
    · rintro ⟨J,h,rfl⟩
      obtain ⟨p,k⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint M L J).mp h
      exact ⟨p,(dis _ p).mp k⟩
    · rintro ⟨p,k⟩
      have e := (dis I p).mpr k
      exact ⟨_,IsLocalization.isPrime_of_isPrime_disjoint M L I p e,
        IsLocalization.under_map_of_isPrime_disjoint M L p e⟩
end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero1.Twelve
