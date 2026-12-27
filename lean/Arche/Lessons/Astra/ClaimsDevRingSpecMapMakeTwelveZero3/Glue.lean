import Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Ends
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Glue

open PrimeSpectrum

abbrev L (n : ℕ) := Localization.Away (n : ℤ)
abbrev S (n : ℕ) := ZMod n × L n
noncomputable abbrev φ (n : ℕ) := Int.castRingHom (S n)
noncomputable abbrev e (n : ℕ) := (primeSpectrumProd (ZMod n) (L n)).symm
noncomputable abbrev A (n : ℕ) := comap (Int.castRingHom (ZMod n))
noncomputable abbrev B (n : ℕ) := comap (algebraMap ℤ (L n))

variable {n : ℕ}

lemma left (Q : PrimeSpectrum (ZMod n)) :
    comap (φ n) (e n (.inl Q)) = A n Q := by
  apply PrimeSpectrum.ext
  ext z
  simp [e, comap_asIdeal, Ideal.mem_comap, Ideal.mem_prod, φ, A]

lemma right (Q : PrimeSpectrum (L n)) :
    comap (φ n) (e n (.inr Q)) = B n Q := by
  apply PrimeSpectrum.ext
  ext z
  simp [e, comap_asIdeal, Ideal.mem_comap, Ideal.mem_prod, φ, B]

lemma closedPart (P : PrimeSpectrum ℤ) : P ∈ Set.range (A n) ↔ (n:ℤ) ∈ P.asIdeal := by
  rw [A, range_comap_of_surjective _ _ (ZMod.ringHom_surjective _),
    ZMod.ker_intCastRingHom, mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]

lemma openPart (P : PrimeSpectrum ℤ) : P ∈ Set.range (B n) ↔ (n:ℤ) ∉ P.asIdeal := by
  rw [B, localization_away_comap_range (L n) (n : ℤ)]
  exact mem_basicOpen _ _

lemma disj (x : PrimeSpectrum (ZMod n)) (y : PrimeSpectrum (L n)) : A n x ≠ B n y := by
  intro eq
  exact (openPart _).mp ⟨y,rfl⟩ ((closedPart _).mp ⟨x,eq⟩)

lemma bij (n : ℕ) : Function.Bijective (comap (φ n)) := by
  constructor
  · intro P Q
    obtain ⟨p,rfl⟩ := (e n).surjective P
    obtain ⟨q,rfl⟩ := (e n).surjective Q
    cases p <;> cases q <;> simp only [left,right]
    · intro h
      have inj : Function.Injective (A n) :=
        comap_injective_of_surjective _ (ZMod.ringHom_surjective _)
      rw [inj h]
    · exact fun h => (disj _ _ h).elim
    · exact fun h => (disj _ _ h.symm).elim
    · intro h
      have inj : Function.Injective (B n) :=
        localization_comap_injective (L n) (Submonoid.powers (n:ℤ))
      rw [inj h]
  · intro P
    by_cases h : (n:ℤ) ∈ P.asIdeal
    · obtain ⟨x,hx⟩ := (closedPart P).mpr h
      exact ⟨_,(left x).trans hx⟩
    · obtain ⟨y,hy⟩ := (openPart P).mpr h
      exact ⟨_,(right y).trans hy⟩
lemma separate (hn : 2 ≤ n) (p : ℕ) (dvd : p ∣ n)
    (P Q : PrimeSpectrum (S n)) (hP : (comap (φ n) P).asIdeal = ⊥)
    (hQ : (comap (φ n) Q).asIdeal = Ideal.span {(p : ℤ)}) :
    ¬ P.asIdeal ≤ Q.asIdeal := by
  have none : (n:ℤ) ∉ (comap (φ n) P).asIdeal := by
    rw [hP,Ideal.mem_bot]
    omega
  have yes : (n:ℤ) ∈ (comap (φ n) Q).asIdeal := by
    rw [hQ,Ideal.mem_span_singleton]
    exact_mod_cast dvd
  obtain ⟨x,hx⟩ := (openPart _).mpr none
  obtain ⟨y,hy⟩ := (closedPart _).mpr yes
  have u := (bij n).1 ((right x).trans hx)
  have v := (bij n).1 ((left y).trans hy)
  rw [← u,← v]
  intro le
  have mem : ((1,0) : S n) ∈ (e n (.inr x)).asIdeal := by
    simp [e,Ideal.mem_prod]
  have bad := le mem
  simp [e,Ideal.mem_prod, (Ideal.ne_top_iff_one _).mp y.isPrime.ne_top] at bad

lemma topology (hn : 2 ≤ n) : ¬ IsHomeomorph (comap (φ n)) := by
  intro h
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := (bij n).2 ⟨⊥,Ideal.isPrime_bot⟩
  obtain ⟨Q,hQ⟩ := (bij n).2 ⟨_,(Int.ideal_span_isMaximal_of_prime p).isPrime⟩
  have eqP := congrArg PrimeSpectrum.asIdeal hP
  have eqQ := congrArg PrimeSpectrum.asIdeal hQ
  apply separate hn p dvd P Q eqP eqQ
  rw [asIdeal_le_asIdeal, le_iff_specializes, ← h.isInducing.specializes_iff,
    ← le_iff_specializes, ← asIdeal_le_asIdeal,eqP]
  exact bot_le
theorem certificate (n : ℕ) :
    Function.Bijective (comap (φ n)) ∧
    (n = 0 ∨ n = 1 → Function.Bijective (φ n)) ∧
    (2 ≤ n →
      (∀ p : ℕ, p.Prime → p ∣ n → ∀ P Q : PrimeSpectrum (S n),
        (comap (φ n) P).asIdeal = ⊥ →
        (comap (φ n) Q).asIdeal = Ideal.span {(p:ℤ)} →
        ¬ P.asIdeal ≤ Q.asIdeal) ∧
      ¬ IsHomeomorph (comap (φ n))) :=
  ⟨bij n, Ends.ends n, fun hn => ⟨fun p _ => separate hn p, topology hn⟩⟩
end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Glue
