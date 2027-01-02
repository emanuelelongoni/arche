import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic

/-!
# A ring map moves the points the other way

Certificate for `ring.spec.map.proof`.  The map `φ*` is Mathlib's `PrimeSpectrum.comap φ`.  Of its
theory only the definition is used: continuity, the two homeomorphisms and the closure of the image
are proved here from the basic open sets, as in the prose.
-/

open PrimeSpectrum Topology

namespace Arche.Lessons.Next.N1Shape.Map

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Step 1: the inverse image of a prime ideal is a prime ideal. -/
theorem pull_prime (φ : R →+* S) {Q : Ideal S} (hQ : Q.IsPrime) : (Q.comap φ).IsPrime where
  ne_top' h := hQ.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have : (1 : R) ∈ Q.comap φ := h ▸ Submodule.mem_top
    simpa using this))
  mem_or_mem' {a b} h := hQ.mem_or_mem (by simpa using h : φ a * φ b ∈ Q)

/-- Step 1: the inverse image of `D(a)` is `D(φ a)`. -/
theorem preimage_basic (φ : R →+* S) (a : R) :
    comap φ ⁻¹' (basicOpen a : Set (PrimeSpectrum R)) = basicOpen (φ a) := by
  ext Q
  show a ∉ Q.asIdeal.comap φ ↔ φ a ∉ Q.asIdeal
  rw [Ideal.mem_comap]

/-- Step 1: as the sets `D(a)` form a base, `φ*` is continuous. -/
theorem continuous_pull (φ : R →+* S) : Continuous (comap φ) := by
  refine isTopologicalBasis_basic_opens.continuous_iff.2 ?_
  rintro _ ⟨a, rfl⟩
  rw [preimage_basic]
  exact isOpen_basicOpen

/-- The comparison of basic open sets in Steps 2 and 3.  Let `φ*` be injective with the image `Y`, and
let each `D(b)` in `Spec S` be some `D(φ a)`.  Then the image of `D(φ a)` is `D(a) ∩ Y`, so open sets
go to open subsets of `Y`, and `φ*` is a homeomorphism onto `Y`. -/
theorem homeo_onto (φ : R →+* S) (Y : Set (PrimeSpectrum R)) (hinj : Function.Injective (comap φ))
    (hY : Set.range (comap φ) = Y)
    (hb : ∀ b : S, ∃ a : R, (basicOpen b : Set (PrimeSpectrum S)) = basicOpen (φ a)) :
    ∃ e : PrimeSpectrum S ≃ₜ Y, ∀ Q, (e Q : PrimeSpectrum R) = comap φ Q := by
  let f : PrimeSpectrum S → Y := fun Q => ⟨comap φ Q, hY ▸ ⟨Q, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun Q Q' h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨P, hP⟩
    obtain ⟨Q, rfl⟩ : P ∈ Set.range (comap φ) := hY ▸ hP
    exact ⟨Q, rfl⟩
  have hc : Continuous f := (continuous_pull φ).subtype_mk _
  have ho : IsOpenMap f := by
    refine isTopologicalBasis_basic_opens.isOpenMap_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hb b
    have : f '' (basicOpen b : Set (PrimeSpectrum S))
        = Subtype.val ⁻¹' (basicOpen a : Set (PrimeSpectrum R)) := by
      rw [ha, ← preimage_basic]
      ext y
      constructor
      · rintro ⟨Q, hQ, rfl⟩
        exact hQ
      · intro hy
        obtain ⟨Q, rfl⟩ := hf.2 y
        exact ⟨Q, hy, rfl⟩
    show IsOpen (f '' (basicOpen b : Set (PrimeSpectrum S)))
    rw [this]
    exact isOpen_basicOpen.preimage continuous_subtypeVal
  exact ⟨(Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hc ho, fun Q => rfl⟩

/-- Step 2: if `φ` is onto and `P` is a prime ideal that contains the kernel, then `φ(P)` is prime. -/
theorem image_prime (φ : R →+* S) (hφ : Function.Surjective φ) {P : Ideal R} (hP : P.IsPrime)
    (hk : RingHom.ker φ ≤ P) : (P.map φ).IsPrime := by
  have key : ∀ a, φ a ∈ P.map φ → a ∈ P := by
    intro a ha
    obtain ⟨p, hp, h⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).1 ha
    have : a - p ∈ P := hk (by rw [RingHom.mem_ker, map_sub, h, sub_self])
    simpa using P.add_mem this hp
  refine ⟨fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (key 1 (h ▸ Submodule.mem_top))), ?_⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := hφ x
  obtain ⟨b, rfl⟩ := hφ y
  rw [← map_mul] at hxy
  exact (hP.mem_or_mem (key _ hxy)).imp (Ideal.mem_map_of_mem φ) (Ideal.mem_map_of_mem φ)

/-- Step 2, part (b). -/
theorem quotient_part (φ : R →+* S) (hφ : Function.Surjective φ) :
    ∃ e : PrimeSpectrum S ≃ₜ zeroLocus (RingHom.ker φ : Set R),
      ∀ Q, (e Q : PrimeSpectrum R) = comap φ Q := by
  refine homeo_onto φ _ ?_ ?_ ?_
  · intro Q Q' h
    have h' : Q.asIdeal.comap φ = Q'.asIdeal.comap φ := congrArg PrimeSpectrum.asIdeal h
    ext1
    rw [← Ideal.map_comap_of_surjective φ hφ Q.asIdeal, h', Ideal.map_comap_of_surjective φ hφ]
  · ext P
    constructor
    · rintro ⟨Q, rfl⟩ a ha
      show φ a ∈ Q.asIdeal
      rw [(RingHom.mem_ker).1 ha]
      exact Q.asIdeal.zero_mem
    · intro hP
      have hk : RingHom.ker φ ≤ P.asIdeal := hP
      refine ⟨⟨P.asIdeal.map φ, image_prime φ hφ P.isPrime hk⟩, ?_⟩
      ext1
      show (P.asIdeal.map φ).comap φ = P.asIdeal
      rw [Ideal.comap_map_of_surjective φ hφ]
      exact sup_eq_left.2 hk
  · intro b
    obtain ⟨a, rfl⟩ := hφ b
    exact ⟨a, rfl⟩

/-- Step 3, part (c). -/
theorem fraction_part [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    ∃ e : PrimeSpectrum S ≃ₜ {P : PrimeSpectrum R | (P.asIdeal : Set R) ∩ M = ∅},
      ∀ Q, (e Q : PrimeSpectrum R) = comap (algebraMap R S) Q := by
  refine homeo_onto (algebraMap R S) _ ?_ ?_ ?_
  · intro Q Q' h
    have h' : Q.asIdeal.under R = Q'.asIdeal.under R :=
      congrArg PrimeSpectrum.asIdeal h
    ext1
    rw [← IsLocalization.map_under M S Q.asIdeal, h', IsLocalization.map_under M S]
  · ext P
    constructor
    · rintro ⟨Q, rfl⟩
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro m ⟨hm, hM⟩
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hm (IsLocalization.map_units S (⟨m, hM⟩ : M)))
    · intro hP
      have hd : Disjoint (M : Set R) (P.asIdeal : Set R) :=
        (Set.disjoint_iff_inter_eq_empty.2 hP).symm
      refine ⟨⟨P.asIdeal.map (algebraMap R S),
        IsLocalization.isPrime_of_isPrime_disjoint M S _ P.isPrime hd⟩, ?_⟩
      ext1
      exact IsLocalization.under_map_of_isPrime_disjoint M S P.isPrime hd
  · intro b
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M b
    refine ⟨a, ?_⟩
    have hu := IsLocalization.map_units S s
    ext Q
    show IsLocalization.mk' S a s ∉ Q.asIdeal ↔ algebraMap R S a ∉ Q.asIdeal
    rw [← IsLocalization.mk'_spec S a s, Ideal.mul_unit_mem_iff_mem _ hu]

/-- Step 4, part (d). -/
theorem closure_part (φ : R →+* S) :
    closure (Set.range (comap φ)) = zeroLocus (RingHom.ker φ : Set R) := by
  -- `a` lies in all prime ideals of the image exactly if a power of `a` lies in the kernel
  have h1 : ∀ a : R, a ∈ vanishingIdeal (Set.range (comap φ)) ↔ ∃ n ≥ 1, a ^ n ∈ RingHom.ker φ := by
    intro a
    have h2 : a ∈ vanishingIdeal (Set.range (comap φ)) ↔ ∀ Q : PrimeSpectrum S, φ a ∈ Q.asIdeal := by
      rw [mem_vanishingIdeal]
      exact ⟨fun h Q => h _ ⟨Q, rfl⟩, by rintro h _ ⟨Q, rfl⟩; exact h Q⟩
    have h3 : (∀ Q : PrimeSpectrum S, φ a ∈ Q.asIdeal) ↔ IsNilpotent (φ a) := by
      rw [nilpotent_iff_mem_prime]
      exact ⟨fun h J hJ => h ⟨J, hJ⟩, fun h Q => h _ Q.isPrime⟩
    rw [h2, h3]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by omega, by rw [RingHom.mem_ker, map_pow, pow_succ, hn, zero_mul]⟩
    · rintro ⟨n, -, hn⟩
      exact ⟨n, by rwa [RingHom.mem_ker, map_pow] at hn⟩
  -- the closure of `A` consists of the primes that contain every element common to all primes of `A`
  rw [← zeroLocus_vanishingIdeal_eq_closure]
  ext P
  constructor
  · intro hP a ha
    exact hP ((h1 a).2 ⟨1, le_rfl, by simpa using ha⟩)
  · intro hP a ha
    obtain ⟨n, -, hn⟩ := (h1 a).1 ha
    exact P.isPrime.mem_of_pow_mem n (hP hn)

/-- The prime ideals of `ℤ` that contain `12` are `(2)` and `(3)`. -/
theorem over_twelve (P : PrimeSpectrum ℤ) :
    (12 : ℤ) ∈ P.asIdeal ↔ P.asIdeal = Ideal.span {2} ∨ P.asIdeal = Ideal.span {3} := by
  have key : ∀ p : ℤ, Prime p → p ∈ P.asIdeal → P.asIdeal = Ideal.span {p} := by
    intro p hp h
    have : (Ideal.span {p}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    exact (this.eq_of_le P.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h)).symm
  constructor
  · intro h
    rw [show (12 : ℤ) = 2 * 2 * 3 by norm_num] at h
    rcases P.isPrime.mem_or_mem h with h | h
    · exact Or.inl (key 2 Int.prime_two ((P.isPrime.mem_or_mem h).elim id id))
    · exact Or.inr (key 3 Int.prime_three h)
  · rintro (h | h) <;> rw [h, Ideal.mem_span_singleton] <;> norm_num

/-- The kernel of `ℤ → ℤ/12` cuts out the primes that contain `12`. -/
theorem range_mod_twelve : Set.range (comap (Int.castRingHom (ZMod 12))) =
    {P | (12 : ℤ) ∈ P.asIdeal} := by
  obtain ⟨e, he⟩ := quotient_part (Int.castRingHom (ZMod 12)) (ZMod.ringHom_surjective _)
  ext P
  have hker : P ∈ zeroLocus (RingHom.ker (Int.castRingHom (ZMod 12)) : Set ℤ) ↔
      (12 : ℤ) ∈ P.asIdeal := by
    rw [ZMod.ker_intCastRingHom, mem_zeroLocus, SetLike.coe_subset_coe,
      Ideal.span_singleton_le_iff_mem]
    norm_cast
  constructor
  · rintro ⟨Q, rfl⟩
    exact hker.1 (he Q ▸ (e Q).2)
  · intro h
    exact ⟨e.symm ⟨P, hker.2 h⟩, by rw [← he, e.apply_symm_apply]⟩

/-- The map `ℤ → ℤ[1/12]` gives all other primes. -/
theorem range_away_twelve : Set.range (comap (algebraMap ℤ (Localization.Away (12 : ℤ)))) =
    {P | (12 : ℤ) ∉ P.asIdeal} := by
  obtain ⟨e, he⟩ := fraction_part (S := Localization.Away (12 : ℤ)) (Submonoid.powers (12 : ℤ))
  ext P
  have hmiss : (P.asIdeal : Set ℤ) ∩ Submonoid.powers (12 : ℤ) = ∅ ↔ (12 : ℤ) ∉ P.asIdeal := by
    constructor
    · intro h h12
      exact Set.eq_empty_iff_forall_notMem.1 h 12 ⟨h12, Submonoid.mem_powers _⟩
    · intro h
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨hm, n, rfl⟩
      exact h (P.isPrime.mem_of_pow_mem n hm)
  constructor
  · rintro ⟨Q, rfl⟩
    exact hmiss.1 (he Q ▸ (e Q).2)
  · intro h
    exact ⟨e.symm ⟨P, hmiss.2 h⟩, by rw [← he, e.apply_symm_apply]⟩

/-- The map `ℤ → ℚ` gives only the zero ideal. -/
theorem range_rat : Set.range (comap (algebraMap ℤ ℚ)) = {P | P.asIdeal = ⊥} := by
  obtain ⟨e, he⟩ := fraction_part (S := ℚ) (nonZeroDivisors ℤ)
  ext P
  have hmiss : (P.asIdeal : Set ℤ) ∩ nonZeroDivisors ℤ = ∅ ↔ P.asIdeal = ⊥ := by
    rw [Set.eq_empty_iff_forall_notMem, eq_bot_iff]
    constructor
    · intro h a ha
      by_contra h0
      exact h a ⟨ha, mem_nonZeroDivisors_of_ne_zero (by simpa using h0)⟩
    · rintro h a ⟨ha, ha0⟩
      exact nonZeroDivisors.ne_zero ha0 (by simpa using h ha)
  constructor
  · rintro ⟨Q, rfl⟩
    exact hmiss.1 (he Q ▸ (e Q).2)
  · intro h
    exact ⟨e.symm ⟨P, hmiss.2 h⟩, by rw [← he, e.apply_symm_apply]⟩

/-- `ring.spec.map.proof`.  Parts (a) to (d) and the examples. -/
theorem spec_map :
    -- (a)
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (φ : R →+* S),
      (∀ Q : PrimeSpectrum S, (Q.asIdeal.comap φ).IsPrime ∧
        (comap φ Q).asIdeal = Q.asIdeal.comap φ) ∧
      Continuous (comap φ) ∧
      (∀ a : R, comap φ ⁻¹' (basicOpen a : Set (PrimeSpectrum R)) = basicOpen (φ a)) ∧
      ∀ (T : Type w) [CommRing T] (ψ : S →+* T), comap (ψ.comp φ) = comap φ ∘ comap ψ) ∧
    -- (b)
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (φ : R →+* S), Function.Surjective φ →
      IsClosed (zeroLocus (RingHom.ker φ : Set R)) ∧
      ∃ e : PrimeSpectrum S ≃ₜ zeroLocus (RingHom.ker φ : Set R),
        ∀ Q, (e Q : PrimeSpectrum R) = comap φ Q) ∧
    -- (c)
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
        [IsLocalization M S],
      ∃ e : PrimeSpectrum S ≃ₜ {P : PrimeSpectrum R | (P.asIdeal : Set R) ∩ M = ∅},
        ∀ Q, (e Q : PrimeSpectrum R) = comap (algebraMap R S) Q) ∧
    -- (d)
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (φ : R →+* S),
      closure (Set.range (comap φ)) = zeroLocus (RingHom.ker φ : Set R)) ∧
    -- the examples
    (Set.range (comap (Int.castRingHom (ZMod 12))) =
      {P | P.asIdeal = Ideal.span {2} ∨ P.asIdeal = Ideal.span {3}}) ∧
    (Set.range (comap (algebraMap ℤ (Localization.Away (12 : ℤ)))) =
      {P | P.asIdeal = Ideal.span {2} ∨ P.asIdeal = Ideal.span {3}}ᶜ) ∧
    (Set.range (comap (algebraMap ℤ ℚ)) = {P | P.asIdeal = ⊥}) ∧
    closure (Set.range (comap (algebraMap ℤ ℚ))) = Set.univ := by
  refine ⟨fun R S _ _ φ => ⟨fun Q => ⟨pull_prime φ Q.isPrime, rfl⟩, continuous_pull φ,
      preimage_basic φ, fun T _ ψ => rfl⟩,
    fun R S _ _ φ hφ => ⟨isClosed_zeroLocus _, quotient_part φ hφ⟩,
    fun R S _ _ _ M _ => fraction_part M, fun R S _ _ φ => closure_part φ, ?_, ?_, range_rat, ?_⟩
  · rw [range_mod_twelve]
    ext P
    exact over_twelve P
  · rw [range_away_twelve]
    ext P
    exact not_congr (over_twelve P)
  · rw [closure_part, (RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ ℚ).injective_int]
    ext P
    simp

end Arche.Lessons.Next.N1Shape.Map
