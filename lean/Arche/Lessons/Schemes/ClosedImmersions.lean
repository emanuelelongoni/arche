import Arche.Lessons.Schemes.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed subschemes of an affine scheme

Certificate for `geo.schemes.closed-immersions.proof`. A closed immersion (`Defs.IsClosedImm`) is a
homeomorphism to a closed subset with surjective maps of stalks. Mathlib's class
`IsClosedImmersion` is the same notion (`isClosedImm_iff`); its theorems are not used.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Arche.Lessons.Schemes.Defs
  Arche.Lessons.Schemes.Functor

namespace Arche.Lessons.Schemes.ClosedImmersions

variable {Z X : Scheme.{u}} {A B : CommRingCat.{u}}

/-- Comparison with Mathlib's class. -/
theorem isClosedImm_iff (F : Z ⟶ X) : IsClosedImm F ↔ IsClosedImmersion F :=
  ⟨fun h => { stalkMap_surjective := h.2, isClosedEmbedding := h.1 },
    fun h => ⟨h.isClosedEmbedding, h.stalkMap_surjective⟩⟩

/-- The germ at a prime ideal of the section of `Spec A` given by `a ∈ A`. -/
noncomputable def specGerm (p : Spec A) : A →+* (Spec A).presheaf.stalk p :=
  ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ p trivial).hom

theorem isUnit_specGerm (p : Spec A) (a : A) : IsUnit (specGerm p a) ↔ a ∉ p.asIdeal := by
  have := isUnit_germ_iff (𝟙 (Spec A)) a p
  rw [sharp_id] at this
  exact this

/-- The stalk of `Spec A` at `p` consists of fractions. -/
theorem exists_fraction (p : Spec A) (y : (Spec A).presheaf.stalk p) :
    ∃ a t : A, t ∉ p.asIdeal ∧ y * specGerm p t = specGerm p a := by
  have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  let : Algebra A ((Spec A).presheaf.stalk p) := AlgebraicGeometry.StructureSheaf.stalkAlgebra A p
  have : IsLocalization.AtPrime ((Spec A).presheaf.stalk p) p.asIdeal :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk A p
  obtain ⟨⟨a, t⟩, h⟩ := IsLocalization.surj p.asIdeal.primeCompl y
  exact ⟨a, t.1, t.2, h⟩

/-- The map of stalks of `Spec φ` sends the germ of `a` to the germ of `φ a`. -/
theorem stalkMap_specGerm (F : Z ⟶ Spec A) (z : Z) (a : A) :
    F.stalkMap z (specGerm (F z) a) = Z.presheaf.germ ⊤ z trivial (sharp F a) :=
  Scheme.Hom.germ_stalkMap_apply F ⊤ z trivial _

/-- Step 1, for a surjective ring map `φ : A → B` with kernel `I`: `Spec φ` is a closed immersion
with the image `V(I)`. -/
theorem specMap_isClosedImm (φ : A ⟶ B) (hφ : Function.Surjective φ) :
    IsClosedImm (Spec.map φ) ∧
      Set.range (Spec.map φ) = {p : Spec A | RingHom.ker φ.hom ≤ p.asIdeal} := by
  have hker : ∀ p : Spec B, RingHom.ker φ.hom ≤ (p.asIdeal).comap φ.hom := fun p a ha => by
    rw [Ideal.mem_comap, (RingHom.mem_ker).1 ha]; exact zero_mem _
  -- the prime ideals of `B` that contain `J` are the prime ideals of `A` that contain `φ⁻¹(J)`
  have himage : ∀ J : Ideal B, Spec.map φ '' {p : Spec B | J ≤ p.asIdeal} =
      {p : Spec A | J.comap φ.hom ≤ p.asIdeal} := by
    intro J
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact Ideal.comap_mono hq
    · intro hp
      have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
      have hk : RingHom.ker φ.hom ≤ p.asIdeal :=
        (Ideal.comap_mono bot_le : Ideal.comap φ.hom ⊥ ≤ _).trans hp
      have hprime := Ideal.map_isPrime_of_surjective hφ hk
      have hc : (p.asIdeal.map φ.hom).comap φ.hom = p.asIdeal := by
        rw [Ideal.comap_map_of_surjective φ.hom hφ]; exact sup_eq_left.2 hk
      refine ⟨⟨p.asIdeal.map φ.hom, hprime⟩, ?_, PrimeSpectrum.ext hc⟩
      intro b hb
      obtain ⟨a, rfl⟩ := hφ b
      exact Ideal.mem_map_of_mem _ (hp hb)
  have hinj : Function.Injective (Spec.map φ) := fun p q h => PrimeSpectrum.ext
    (Ideal.comap_injective_of_surjective φ.hom hφ (congrArg PrimeSpectrum.asIdeal h))
  refine ⟨⟨.of_continuous_injective_isClosedMap (Spec.map φ).continuous hinj ?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal S).1 hS
    have h := himage J
    refine (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).2 ⟨J.comap φ.hom, ?_⟩
    rw [hJ]
    exact h
  · -- a germ `b / t` comes from `a / s` with `φ a = b` and `φ s = t`
    intro p y
    obtain ⟨b, t, ht, hy⟩ := exists_fraction p y
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨s, rfl⟩ := hφ t
    have h : ∀ a, (Spec.map φ).stalkMap p (specGerm (Spec.map φ p) a) = specGerm p (φ a) := by
      intro a
      rw [stalkMap_specGerm, sharp_specMap]; rfl
    have hu : IsUnit (specGerm (Spec.map φ p) s) := (isUnit_specGerm _ _).2 ht
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine ⟨specGerm _ a * v, ?_⟩
    have hv' := congrArg ((Spec.map φ).stalkMap p).hom hv
    rw [map_mul, map_one] at hv'
    refine (map_mul ((Spec.map φ).stalkMap p).hom _ _).trans ?_
    change (Spec.map φ).stalkMap p (specGerm (Spec.map φ p) a) * _ = _
    rw [h, ← hy, ← h, mul_assoc]
    exact (congrArg (y * ·) hv').trans (mul_one y)
  · have h := himage ⊥
    rw [← Set.image_univ]
    refine (congrArg _ (Set.eq_univ_of_forall fun p => ?_).symm).trans h
    exact (bot_le : (⊥ : Ideal B) ≤ p.asIdeal)

/-- Step 2. If `F : Z ⟶ Spec A` is a closed immersion, then `Z` is the union of finitely many
affine sets `F⁻¹(D(a))`, and the intersection of two of them is affine. -/
theorem exists_finite_cover {F : Z ⟶ Spec A} (hF : IsClosedImm F) :
    ∃ E : Finset A, (∀ a : E, IsAffineOpen (Z.basicOpen (sharp F a.1))) ∧
      (⨆ a : E, Z.basicOpen (sharp F a.1) = ⊤) ∧
      ∀ a b : E, IsAffineOpen (Z.basicOpen (sharp F a.1) ⊓ Z.basicOpen (sharp F b.1)) := by
  -- the affine sets of this form
  let E : Set A := {a | IsAffineOpen (Z.basicOpen (sharp F a))}
  have hE : ∀ z : Z, ∃ a ∈ E, a ∉ (F z).asIdeal := by
    intro z
    obtain ⟨V, hzV⟩ := Opens.mem_iSup.1 ((iSup_affine_le (⊤ : Z.Opens)).ge (trivial : z ∈ ⊤))
    obtain ⟨U, hU⟩ := V
    obtain ⟨W, hW, hWU⟩ := hF.isClosedEmbedding.isInducing.isOpen_iff.1 U.2
    have hzW : F z ∈ W := by change z ∈ F ⁻¹' W; rw [hWU]; exact hzV
    obtain ⟨_, ⟨a, rfl⟩, hza, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzW hW
    refine ⟨a, ?_, hza⟩
    have h1 : Z.basicOpen (sharp F a) ≤ U := by
      rw [← preimage_basicOpen]
      intro x hx
      have : x ∈ F ⁻¹' W := hle hx
      rwa [hWU] at this
    have h2 := hU.1.basicOpen (res le_top (sharp F a))
    rwa [Z.basicOpen_res _ (homOfLE le_top).op, inf_eq_right.2 h1] at h2
  -- finitely many of them generate the unit ideal together with an ideal of the closed set
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    hF.isClosedEmbedding.isClosed_range
  have hJ' : ∀ p : Spec A, J ≤ p.asIdeal → p ∈ Set.range F := fun p hp => hJ.ge hp
  have htop : J ⊔ Ideal.span E = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨z, hz⟩ := hJ' ⟨M, hM.isPrime⟩ (le_sup_left.trans hle)
    obtain ⟨a, ha, haz⟩ := hE z
    rw [hz] at haz
    exact haz (hle (le_sup_right (a := J) (Ideal.subset_span ha)))
  obtain ⟨j, hj, e, he, hje⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
  obtain ⟨T, hTE, heT⟩ := Submodule.mem_span_finite_of_mem_span he
  refine ⟨T, fun a => hTE a.2, ?_, fun a b => ?_⟩
  · refine top_le_iff.1 fun z _ => ?_
    by_contra hz
    have hall : ∀ a ∈ T, a ∈ (F z).asIdeal := by
      intro a ha
      by_contra h
      refine hz (Opens.mem_iSup.2 ⟨⟨a, ha⟩, ?_⟩)
      rw [← preimage_basicOpen]
      exact h
    have hz' : J ≤ (F z).asIdeal := hJ.le ⟨z, rfl⟩
    have h1 : (1 : A) ∈ (F z).asIdeal := by
      rw [← hje]
      exact add_mem (hz' hj) (Submodule.span_le.2 hall heT)
    exact (PrimeSpectrum.isPrime (F z)).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have h2 := (show IsAffineOpen (Z.basicOpen (sharp F a.1)) from hTE a.2).basicOpen
      (res le_top (sharp F b.1))
    rwa [Z.basicOpen_res _ (homOfLE le_top).op] at h2

/-- Step 3. A closed immersion to `Spec A` with injective ring map is an isomorphism. -/
theorem isIso_of_injective {F : Z ⟶ Spec A} (hF : IsClosedImm F)
    (hi : Function.Injective (sharp F)) : IsIso F := by
  obtain ⟨E, hE, hcov, hEE⟩ := exists_finite_cover hF
  -- a section of `Z` that comes from `A` and vanishes where `a` is invertible
  have key : ∀ a b : A, res (Z.basicOpen_le (sharp F a)) (sharp F b) = 0 →
      ∃ n : ℕ, a ^ n * b = 0 := by
    intro a b h
    have hbij := StructureSheaf.fracMap_bijective (fun a : E => Z.basicOpen (sharp F a.1)) hE hcov
      (fun a b => ⟨Fin 1, inferInstance, fun _ => _, fun _ => hEE a b, by simp⟩) (sharp F a)
    have h0 : algebraMap Γ(Z, ⊤) (Localization.Away (sharp F a)) (sharp F b) = 0 := by
      refine hbij.1 ?_
      rw [map_zero, ← h]
      exact IsLocalization.Away.lift_eq _ (StructureSheaf.isUnit_res (sharp F a)) _
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (sharp F a)) _ _).1 h0
    refine ⟨n, hi ?_⟩
    change (sharp F).hom _ = (sharp F).hom _
    rw [map_mul, map_pow, map_zero]
    exact hn
  -- the closed set is everything
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    hF.isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective F := by
    intro p
    refine hJ.ge fun a ha => ?_
    have hempty : Z.basicOpen (sharp F a) = ⊥ := by
      rw [← preimage_basicOpen]
      ext z
      refine iff_of_false (fun h => h ?_) (fun h => h)
      exact hJ.le ⟨z, rfl⟩ ha
    obtain ⟨n, hn⟩ := key a 1 (by
      have : Subsingleton Γ(Z, Z.basicOpen (sharp F a)) := by rw [hempty]; infer_instance
      exact Subsingleton.elim _ _)
    rw [mul_one] at hn
    exact (PrimeSpectrum.isPrime p).mem_of_pow_mem n (hn ▸ zero_mem _)
  have hhomeo : IsHomeomorph F :=
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨hF.isClosedEmbedding.isEmbedding, hsurj⟩
  -- the maps on sections over `D(a)` are injective, so the maps of stalks are
  have hst : ∀ z, Function.Injective (F.stalkMap z) := by
    intro z
    refine (injective_iff_map_eq_zero (F.stalkMap z).hom).2 fun y hy => ?_
    obtain ⟨b, t, ht, hyt⟩ := exists_fraction (F z) y
    -- the germ of `F^♯(b)` at `z` is zero, so this section vanishes on some `Z_a`
    have h0 : Z.presheaf.germ ⊤ z trivial (sharp F b) = Z.presheaf.germ ⊤ z trivial 0 := by
      rw [map_zero, ← stalkMap_specGerm, ← hyt]
      refine (map_mul (F.stalkMap z).hom _ _).trans ?_
      rw [hy, zero_mul]
    obtain ⟨W, hzW, i, i', hW⟩ := Z.presheaf.germ_eq z trivial trivial _ _ h0
    obtain ⟨W', hW', hWW'⟩ := hF.isClosedEmbedding.isInducing.isOpen_iff.1 W.2
    have hzW' : F z ∈ W' := by change z ∈ F ⁻¹' W'; rw [hWW']; exact hzW
    obtain ⟨_, ⟨a, rfl⟩, hza, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzW' hW'
    have hle' : Z.basicOpen (sharp F a) ≤ W := by
      rw [← preimage_basicOpen]
      intro x hx
      have : x ∈ F ⁻¹' W' := hle hx
      rwa [hWW'] at this
    obtain ⟨n, hn⟩ := key a b (by
      have h1 : res (le_top : W ≤ ⊤) (sharp F b) = res le_top 0 := hW
      rw [← res_res le_top hle', h1, map_zero, map_zero])
    have hu : IsUnit (specGerm (F z) a) := (isUnit_specGerm _ _).2 hza
    have hb : specGerm (F z) b = 0 := by
      have := congrArg (specGerm (F z)) hn
      rw [map_mul, map_pow, map_zero] at this
      exact (hu.pow n).mul_right_eq_zero.1 this
    rw [hb] at hyt
    exact ((isUnit_specGerm _ _).2 ht).mul_left_eq_zero.1 hyt
  rw [isIso_iff_isIso_stalkMap]
  refine ⟨(TopCat.isIso_iff_isHomeomorph _).2 hhomeo, fun z => ?_⟩
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hst z, hF.surjective_stalkMap z⟩

/-- The closed subscheme `Spec A/I` of `Spec A`. -/
noncomputable abbrev quot (I : Ideal A) : Spec (.of (A ⧸ I)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

theorem ker_sharp_quot (I : Ideal A) : RingHom.ker (sharp (quot I)).hom = I := by
  rw [sharp_specMap]
  ext a
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff (Scheme.ΓSpecIso (.of (A ⧸ I))).inv.hom
    ((ConcreteCategory.isIso_iff_bijective _).1
      (inferInstance : IsIso (Scheme.ΓSpecIso (.of (A ⧸ I))).inv)).1

/-- Step 4, part (b). -/
theorem existsUnique_iso {F : Z ⟶ Spec A} (hF : IsClosedImm F) :
    (∃! e : Z ≅ Spec (.of (A ⧸ RingHom.ker (sharp F).hom)), e.hom ≫ quot _ = F) ∧
      Function.Surjective (sharp F) := by
  set I := RingHom.ker (sharp F).hom
  let γ : CommRingCat.of (A ⧸ I) ⟶ Γ(Z, ⊤) := CommRingCat.ofHom (RingHom.kerLift (sharp F).hom)
  let G : Z ⟶ Spec (.of (A ⧸ I)) := ofRingHom γ
  have hγ : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ γ = sharp F := by ext a; rfl
  have hG : G ≫ quot I = F := sharp_injective (by rw [sharp_comp_specMap, sharp_ofRingHom, hγ])
  have hq := (specMap_isClosedImm (CommRingCat.ofHom (Ideal.Quotient.mk I))
    Ideal.Quotient.mk_surjective).1
  have hGc : IsClosedImm G := by
    constructor
    · refine (Topology.IsClosedEmbedding.of_comp_iff hq.isClosedEmbedding).1 ?_
      have := hF.isClosedEmbedding
      rw [← hG] at this
      simpa using this
    · intro z
      have := hF.surjective_stalkMap z
      rw [← hG, Scheme.Hom.stalkMap_comp] at this
      exact Function.Surjective.of_comp (g := (quot I).stalkMap (G z)) this
  have : IsIso G := isIso_of_injective hGc (by
    rw [sharp_ofRingHom]; exact RingHom.kerLift_injective _)
  refine ⟨⟨asIso G, hG, fun e he => ?_⟩, ?_⟩
  · ext1
    refine sharp_injective ?_
    have h : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ sharp e.hom =
        CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ sharp G := by
      rw [← sharp_comp_specMap, ← sharp_comp_specMap, hG]; exact congrArg sharp he
    ext a
    exact congrArg (fun t => t a) h
  · have h1 : IsIso (sharp G) := by
      have : IsIso G.appTop := inferInstanceAs (IsIso (G.app ⊤))
      unfold sharp; infer_instance
    rw [← hγ, ← sharp_ofRingHom γ]
    exact ((ConcreteCategory.isIso_iff_bijective _).1 h1).2.comp Ideal.Quotient.mk_surjective

/-- Step 4, part (c). -/
theorem eq_of_iso {I J : Ideal A} (e : Spec (.of (A ⧸ I)) ≅ Spec (.of (A ⧸ J)))
    (he : e.hom ≫ quot J = quot I) : I = J := by
  have hinj : Function.Injective e.hom.appTop := by
    have : IsIso e.hom.appTop := inferInstanceAs (IsIso (e.hom.app ⊤))
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).1
  rw [← ker_sharp_quot I, ← ker_sharp_quot J, ← he, sharp_comp]
  ext a
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact map_eq_zero_iff e.hom.appTop.hom hinj

/-- Certifies `geo.schemes.closed-immersions.proof`: parts (a), (b), (c), and the example of the
ideals `(x)` and `(x ^ 2)`. -/
theorem main (A : CommRingCat.{u}) :
    (∀ I : Ideal A, IsClosedImm (quot I) ∧
      Set.range (quot I) = {p : Spec A | I ≤ p.asIdeal}) ∧
    (∀ (Z : Scheme.{u}) (F : Z ⟶ Spec A), IsClosedImm F →
      (∃! e : Z ≅ Spec (.of (A ⧸ RingHom.ker (sharp F).hom)), e.hom ≫ quot _ = F) ∧
      IsAffine Z ∧ Function.Surjective (sharp F)) ∧
    (∀ (I J : Ideal A) (e : Spec (.of (A ⧸ I)) ≅ Spec (.of (A ⧸ J))),
      e.hom ≫ quot J = quot I → I = J) ∧
    ∀ (K : Type u) [Field K],
      let I : Ideal (CommRingCat.of (Polynomial K)) := Ideal.span {Polynomial.X}
      let J : Ideal (CommRingCat.of (Polynomial K)) := Ideal.span {Polynomial.X ^ 2}
      Set.range (quot I) = Set.range (quot J) ∧
        ¬ ∃ e : Spec (.of (_ ⧸ I)) ≅ Spec (.of (_ ⧸ J)), e.hom ≫ quot J = quot I := by
  have ha : ∀ (A : CommRingCat.{u}) (I : Ideal A), IsClosedImm (quot I) ∧
      Set.range (quot I) = {p : Spec A | I ≤ p.asIdeal} := fun A I => by
    have h := specMap_isClosedImm (CommRingCat.ofHom (Ideal.Quotient.mk I))
      Ideal.Quotient.mk_surjective
    rw [CommRingCat.hom_ofHom, Ideal.mk_ker] at h
    exact h
  refine ⟨ha A, fun Z F hF => ?_, fun I J e he => eq_of_iso e he, fun K _ => ?_⟩
  · obtain ⟨h1, h2⟩ := existsUnique_iso hF
    exact ⟨h1, (isAffine_iff_exists_iso Z).2 ⟨_, ⟨h1.choose⟩⟩, h2⟩
  · intro I J
    refine ⟨?_, fun ⟨e, he⟩ => ?_⟩
    · rw [(ha _ I).2, (ha _ J).2]
      ext p
      have := PrimeSpectrum.isPrime p
      change Ideal.span _ ≤ _ ↔ Ideal.span _ ≤ _
      rw [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
      exact (this.pow_mem_iff_mem 2 two_pos).symm
    · have h : (Polynomial.X : Polynomial K) ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ 2} := by
        have := eq_of_iso e he
        change _ ∈ J
        rw [← this]
        exact Ideal.mem_span_singleton_self _
      rw [Ideal.mem_span_singleton] at h
      have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
      simp at this

end Arche.Lessons.Schemes.ClosedImmersions
