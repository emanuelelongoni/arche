import Arche.Lessons.Next.N1Shape.Fibre

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Product

open PrimeSpectrum Arche.Lessons.Next.N1Shape.Fibre

abbrev S := ZMod 12 × ZMod 18
abbrev φ := Int.castRingHom S
noncomputable abbrev e := (primeSpectrumProd (ZMod 12) (ZMod 18)).symm

lemma one (P : PrimeSpectrum ℤ) (n : ℕ) (h : (n : ℤ) ∈ P.asIdeal) :
    ∃! Q, comap (Int.castRingHom (ZMod n)) Q = P := by
  have hs := ZMod.ringHom_surjective (Int.castRingHom (ZMod n))
  have hm : P ∈ Set.range (comap (Int.castRingHom (ZMod n))) := by
    rw [range_comap_of_surjective _ _ hs, ZMod.ker_intCastRingHom, mem_zeroLocus,
      SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
    exact h
  obtain ⟨Q,hQ⟩ := hm
  exact ⟨Q, hQ, fun Q' h' => comap_injective_of_surjective _ hs (h'.trans hQ.symm)⟩

lemma left (Q : PrimeSpectrum (ZMod 12)) :
    comap φ (e (.inl Q)) = comap (Int.castRingHom (ZMod 12)) Q := by
  apply PrimeSpectrum.ext
  ext z
  simp [e, comap_asIdeal, Ideal.mem_comap, Ideal.mem_prod, φ]

lemma right (Q : PrimeSpectrum (ZMod 18)) :
    comap φ (e (.inr Q)) = comap (Int.castRingHom (ZMod 18)) Q := by
  apply PrimeSpectrum.ext
  ext z
  simp [e, comap_asIdeal, Ideal.mem_comap, Ideal.mem_prod, φ]

lemma two (P : PrimeSpectrum ℤ) (h : (12 : ℤ) ∈ P.asIdeal) (k : (18 : ℤ) ∈ P.asIdeal) :
    (fibre φ P.asIdeal).ncard = 2 := by
  obtain ⟨a,ha,ua⟩ := one P 12 h
  obtain ⟨b,hb,ub⟩ := one P 18 k
  have eq : fibre φ P.asIdeal = {e (.inl a), e (.inr b)} := by
    ext Q
    obtain ⟨q,rfl⟩ := e.surjective Q
    change ((comap φ (e q)).asIdeal = P.asIdeal) ↔ _
    rw [← PrimeSpectrum.ext_iff]
    cases q with
    | inl x =>
      simp only [left, Set.mem_insert_iff, Set.mem_singleton_iff, e.injective.eq_iff,
        Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨ua x, fun h => h.symm ▸ ha⟩
    | inr x =>
      simp only [right, Set.mem_insert_iff, Set.mem_singleton_iff, e.injective.eq_iff,
        Sum.inr.injEq, reduceCtorEq, false_or]
      exact ⟨ub x, fun h => h.symm ▸ hb⟩
  rw [eq, Set.ncard_pair (by simp)]

lemma none (I : Ideal ℤ) (h : (36 : ℤ) ∉ I) : fibre φ I = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Q hQ
  apply h
  rw [← show Q.asIdeal.comap φ = I from hQ, Ideal.mem_comap,
      show φ 36 = 0 by decide]
  exact Q.asIdeal.zero_mem

theorem product_over :
    (fibre φ (Ideal.span {2})).ncard = 2 ∧ (fibre φ (Ideal.span {3})).ncard = 2 ∧
    fibre φ (Ideal.span {5}) = ∅ ∧ fibre φ ⊥ = ∅ := by
  have p (x : ℤ) (hx : Prime x) : (Ideal.span {x} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  refine ⟨two ⟨_,p 2 Int.prime_two⟩ ?_ ?_, two ⟨_,p 3 Int.prime_three⟩ ?_ ?_,
    none _ ?_, none _ ?_⟩ <;> simp [Ideal.mem_span_singleton]

end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Product
