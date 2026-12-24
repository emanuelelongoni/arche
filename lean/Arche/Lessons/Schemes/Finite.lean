import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.Tactic

/-!
Finite morphisms of schemes, for the atom `geo.schemes.finite.proof`.
-/

namespace Arche.Lessons.Schemes.Finite

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- The definition in the atom: `X` is a union of affine open sets `U` with affine inverse image
and with `𝒪(F⁻¹(U))` a finitely generated module over `𝒪(U)`. -/
def IsFiniteMorphism {X Y : Scheme.{u}} (F : Y ⟶ X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen (F ⁻¹ᵁ U) ∧ (F.app U).hom.Finite

section Rings

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Step 1. The image of `V(J)` is `V(φ⁻¹(J))`. -/
theorem image_zeroLocus (φ : A →+* B) (fin : φ.Finite) (J : Ideal B) :
    PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus J =
      PrimeSpectrum.zeroLocus (J.comap φ : Ideal A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨Q, hQ, rfl⟩ a ha
    exact hQ ha
  · intro P hP
    -- `A/I` is a subring of `B/J`, and `B/J` is finitely generated, hence integral, over it.
    let I := J.comap φ
    let ψ : A ⧸ I →+* B ⧸ J := Ideal.quotientMap J φ le_rfl
    have inj : Function.Injective ψ := Ideal.quotientMap_injective
    have finQ : ψ.Finite := by
      apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk I)
      have : ψ.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp φ := by ext; rfl
      rw [this]
      exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp fin
    have integral : ψ.IsIntegral := finQ.to_isIntegral
    let p : Ideal (A ⧸ I) := P.asIdeal.map (Ideal.Quotient.mk I)
    have ker : RingHom.ker (Ideal.Quotient.mk I) ≤ P.asIdeal := by rw [Ideal.mk_ker]; exact hP
    have : p.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ker
    -- going-up gives a prime ideal of `B/J` over `P/I`
    obtain ⟨q, hq, e⟩ : ∃ q : Ideal (B ⧸ J), q.IsPrime ∧ q.comap ψ = p := by
      let := ψ.toAlgebra
      have : Algebra.IsIntegral (A ⧸ I) (B ⧸ J) := ⟨integral⟩
      obtain ⟨q, -, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal (B ⧸ J))
        (fun a ha => by
          have : ψ a = 0 := ha
          rw [(map_eq_zero_iff ψ inj).mp this]; exact zero_mem _)
      exact ⟨q, hq, e⟩
    refine ⟨⟨q.comap (Ideal.Quotient.mk J), inferInstance⟩, ?_, ?_⟩
    · intro b hb
      change Ideal.Quotient.mk J b ∈ q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]; exact zero_mem _
    · apply PrimeSpectrum.ext
      change (q.comap (Ideal.Quotient.mk J)).comap φ = P.asIdeal
      have back : p.comap (Ideal.Quotient.mk I) = P.asIdeal := by
        rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective]
        exact sup_eq_left.mpr ker
      rw [← back, ← e]; rfl

/-- Part (c), the case `J = 0` of step 1. -/
theorem surjective_comap (φ : A →+* B) (fin : φ.Finite) (inj : Function.Injective φ) :
    Function.Surjective (PrimeSpectrum.comap φ) := by
  intro P
  have h := image_zeroLocus φ fin ⊥
  have zero : (⊥ : Ideal B).comap φ = ⊥ := by
    rw [← RingHom.ker_eq_comap_bot]; exact (RingHom.injective_iff_ker_eq_bot φ).mp inj
  have mem : P ∈ PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus ((⊥ : Ideal B) : Set B) := by
    rw [h, zero]
    intro a ha
    rw [(show a = 0 from ha)]; exact zero_mem _
  obtain ⟨Q, -, e⟩ := mem
  exact ⟨Q, e⟩

/-- Step 2, the algebra `C`: a prime ideal of an algebra of finite dimension is maximal. -/
theorem maximal_of_prime {k C : Type u} [Field k] [CommRing C] [Algebra k C] [Module.Finite k C]
    (Q : Ideal C) [Q.IsPrime] : Q.IsMaximal := by
  apply Ideal.Quotient.maximal_of_isField
  refine ⟨exists_pair_ne _, mul_comm, fun {a} ha => ?_⟩
  -- multiplication by `a ≠ 0` is injective, so it is bijective
  have inj : Function.Injective (LinearMap.mulLeft k a) := mul_right_injective₀ ha
  exact (LinearMap.injective_iff_surjective.mp inj) 1

/-- Step 2, the count: at most `dim C` prime ideals. -/
theorem card_primes_le {k C : Type u} [Field k] [CommRing C] [Algebra k C] [Module.Finite k C]
    (t : Finset (PrimeSpectrum C)) : t.card ≤ Module.finrank k C := by
  let I : t → Ideal C := fun Q => Q.1.asIdeal
  have coprime : Pairwise (Function.onFun IsCoprime I) := by
    intro Q Q' ne
    have := maximal_of_prime (k := k) (I Q)
    have := maximal_of_prime (k := k) (I Q')
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne ‹_› ‹_›
      (fun h => ne (Subtype.ext (PrimeSpectrum.ext h)))
  let π : C →ₗ[k] (∀ Q : t, C ⧸ I Q) := LinearMap.pi fun Q => (Ideal.Quotient.mkₐ k (I Q)).toLinearMap
  have surj : Function.Surjective π := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj coprime y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨c, hz⟩
  calc t.card = ∑ _Q : t, 1 := by simp
    _ ≤ ∑ Q : t, Module.finrank k (C ⧸ I Q) := Finset.sum_le_sum fun Q _ => by
        have : Nontrivial (C ⧸ I Q) := inferInstance
        exact Module.finrank_pos
    _ = Module.finrank k (∀ Q : t, C ⧸ I Q) := (Module.finrank_pi_fintype k).symm
    _ ≤ Module.finrank k C := LinearMap.finrank_le_finrank_of_surjective surj

/-- Step 2. Only finitely many prime ideals of `B` lie over `P`. -/
theorem finite_fibre (φ : A →+* B) (fin : φ.Finite) (P : PrimeSpectrum A) :
    (PrimeSpectrum.comap φ ⁻¹' {P}).Finite := by
  let := φ.toAlgebra
  have : Module.Finite A B := fin
  let S := P.asIdeal.primeCompl
  let R := Localization S
  let L := Localization (Algebra.algebraMapSubmonoid B S)
  have : Module.Finite R L := Module.Finite.of_isLocalization A B S
  let m : Ideal R := IsLocalRing.maximalIdeal R
  let N : Ideal L := P.asIdeal.map (algebraMap A L)
  let C := L ⧸ N
  have mN : m ≤ N.comap (algebraMap R L) := by
    rw [← Ideal.map_le_iff_le_comap, show m = P.asIdeal.map (algebraMap A R) from
      (Localization.AtPrime.map_eq_maximalIdeal).symm, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq A R L]
  -- `C` is an algebra of finite dimension over the field `k = A_P / P A_P`
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let ψ : R ⧸ m →+* C := Ideal.quotientMap N (algebraMap R L) mN
  let := ψ.toAlgebra
  have : Module.Finite (R ⧸ m) C := by
    change ψ.Finite
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk m)
    have : ψ.comp (Ideal.Quotient.mk m) = (Ideal.Quotient.mk N).comp (algebraMap R L) := by
      ext; rfl
    rw [this]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)
  have finC : Finite (PrimeSpectrum C) := by
    rw [← Set.finite_univ_iff]
    by_contra inf
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_subset_card_eq inf (Module.finrank (R ⧸ m) C + 1)
    have := card_primes_le (k := R ⧸ m) t
    omega
  -- the prime ideals over `P` come from prime ideals of `C`
  let θ : B →+* C := (Ideal.Quotient.mk N).comp (algebraMap B L)
  apply (Set.finite_range (PrimeSpectrum.comap θ)).subset
  intro Q hQ
  have lies : Q.asIdeal.comap φ = P.asIdeal := congrArg PrimeSpectrum.asIdeal hQ
  have disj : Disjoint (Algebra.algebraMapSubmonoid B S : Set B) Q.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    exact hs (lies ▸ h : s ∈ P.asIdeal)
  let q : Ideal L := Q.asIdeal.map (algebraMap B L)
  have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Algebra.algebraMapSubmonoid B S) L _ Q.isPrime disj
  have qB : q.comap (algebraMap B L) = Q.asIdeal := IsLocalization.under_map_of_isPrime_disjoint
    (Algebra.algebraMapSubmonoid B S) L Q.isPrime disj
  have Nq : N ≤ q := by
    rw [show N = (P.asIdeal.map φ).map (algebraMap B L) by
      rw [Ideal.map_map]; exact congrArg (fun f => P.asIdeal.map f) (IsScalarTower.algebraMap_eq A B L)]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr lies.ge)
  have ker : RingHom.ker (Ideal.Quotient.mk N) ≤ q := by rwa [Ideal.mk_ker]
  refine ⟨⟨q.map (Ideal.Quotient.mk N),
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ker⟩, PrimeSpectrum.ext ?_⟩
  change ((q.map (Ideal.Quotient.mk N)).comap (Ideal.Quotient.mk N)).comap (algebraMap B L) = _
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr ker, qB]

end Rings

section Schemes

variable {X Y : Scheme.{u}} (F : Y ⟶ X)

/-- Over an affine open set `U` with affine inverse image, `F` is `Spec` of `𝒪(U) → 𝒪(F⁻¹(U))`. -/
theorem on_piece {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (F ⁻¹ᵁ U))
    (q : PrimeSpectrum Γ(Y, F ⁻¹ᵁ U)) :
    hU.fromSpec (PrimeSpectrum.comap (F.app U).hom q) = F (hV.fromSpec q) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec F hU hV le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact congr($h q)

/-- Step 3, part (a): the image of a closed set is closed on each piece. -/
theorem closed_image (fin : IsFiniteMorphism F) (Z : Set Y) (hZ : IsClosed Z) :
    IsClosed (F '' Z) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, xU, hU, hV, f⟩ := fin x
  let W : Set (PrimeSpectrum Γ(X, U)) := hU.fromSpec ⁻¹' (F '' Z)
  have eq : W = PrimeSpectrum.comap (F.app U).hom '' (hV.fromSpec ⁻¹' Z) := by
    ext p
    constructor
    · rintro ⟨y, hy, e⟩
      have yV : y ∈ F ⁻¹ᵁ U := by
        change F y ∈ U
        rw [e, ← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨p, rfl⟩
      rw [← SetLike.mem_coe, ← hV.range_fromSpec] at yV
      obtain ⟨q, rfl⟩ := yV
      refine ⟨q, hy, hU.fromSpec.isOpenEmbedding.injective ?_⟩
      exact (on_piece F hU hV q).trans e
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, (on_piece F hU hV q).symm⟩
  have closed : IsClosed W := by
    obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
      (hZ.preimage hV.fromSpec.continuous)
    rw [eq]
    erw [hJ]
    rw [image_zeroLocus _ f]
    exact PrimeSpectrum.isClosed_zeroLocus _
  refine ⟨hU.fromSpec '' Wᶜ, ?_, hU.fromSpec.isOpenEmbedding.isOpenMap _ closed.isOpen_compl, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hp
  · rw [← SetLike.mem_coe, ← hU.range_fromSpec] at xU
    obtain ⟨p, rfl⟩ := xU
    exact ⟨p, hx, rfl⟩

/-- Step 3, part (b): the fibres are finite. -/
theorem fibre_finite (fin : IsFiniteMorphism F) (x : X) : (F ⁻¹' {x}).Finite := by
  obtain ⟨U, xU, hU, hV, f⟩ := fin x
  have xU' := xU
  rw [← SetLike.mem_coe, ← hU.range_fromSpec] at xU
  obtain ⟨p, rfl⟩ := xU
  apply ((finite_fibre _ f p).image hV.fromSpec).subset
  intro y hy
  have yV : y ∈ F ⁻¹ᵁ U := by
    change F y ∈ U
    rw [show F y = _ from hy]; exact xU'
  rw [← SetLike.mem_coe, ← hV.range_fromSpec] at yV
  obtain ⟨q, rfl⟩ := yV
  exact ⟨q, hU.fromSpec.isOpenEmbedding.injective ((on_piece F hU hV q).trans hy), rfl⟩

end Schemes

/-- geo.schemes.finite.proof, parts (a), (b) and (c). -/
theorem finite_morphisms :
    (∀ {X Y : Scheme.{u}} (F : Y ⟶ X), IsFiniteMorphism F →
      (∀ Z : Set Y, IsClosed Z → IsClosed (F '' Z)) ∧ ∀ x : X, (F ⁻¹' {x}).Finite) ∧
    ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B), Function.Injective φ.hom → φ.hom.Finite →
      Function.Surjective (Spec.map φ) :=
  ⟨fun F fin => ⟨closed_image F fin, fibre_finite F fin⟩,
    fun φ inj fin => surjective_comap φ.hom fin inj⟩

end Arche.Lessons.Schemes.Finite
