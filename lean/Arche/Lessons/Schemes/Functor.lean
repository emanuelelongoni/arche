import Arche.Lessons.Schemes.StructureSheaf

/-!
# Maps to an affine scheme

Certificate for `geo.schemes.functor.proof`. `sharp F` is the ring map `F^♯ : A → Γ(X)` of a
morphism `F : X ⟶ Spec A`. The adjunction between `Γ` and `Spec` in Mathlib is not used; the
isomorphism `U ≅ Spec O(U)` for an affine scheme `U` is.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Arche.Lessons.Schemes.Defs

namespace Arche.Lessons.Schemes.Functor

variable {X Y : Scheme.{u}} {A B : CommRingCat.{u}}

/-- The map of global sections `F^♯ : A → Γ(X)` of a morphism `F : X ⟶ Spec A`. -/
noncomputable def sharp (F : X ⟶ Spec A) : A ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso A).inv ≫ F.appTop

/-- Part (c), first half. -/
theorem sharp_comp (G : Y ⟶ X) (F : X ⟶ Spec A) : sharp (G ≫ F) = sharp F ≫ G.appTop := by
  simp [sharp]

/-- Part (c), second half. -/
theorem sharp_comp_specMap (F : X ⟶ Spec A) (ψ : B ⟶ A) :
    sharp (F ≫ Spec.map ψ) = ψ ≫ sharp F := by
  simp [sharp]

theorem sharp_id : sharp (𝟙 (Spec A)) = (Scheme.ΓSpecIso A).inv := by simp [sharp]

theorem sharp_specMap (ψ : B ⟶ A) : sharp (Spec.map ψ) = ψ ≫ (Scheme.ΓSpecIso A).inv := by
  simp [sharp]

/-- Step 1. The map of stalks is local, so `F^♯(a)` is a unit at `x` exactly if `a ∉ F(x)`. -/
theorem isUnit_germ_iff (F : X ⟶ Spec A) (a : A) (x : X) :
    IsUnit (X.presheaf.germ ⊤ x trivial (sharp F a)) ↔ a ∉ (F x).asIdeal := by
  have e : X.presheaf.germ ⊤ x trivial (sharp F a) =
      F.stalkMap x ((Spec A).presheaf.germ ⊤ (F x) trivial ((Scheme.ΓSpecIso A).inv a)) :=
    (Scheme.Hom.germ_stalkMap_apply F ⊤ x trivial _).symm
  rw [e]
  refine (isUnit_map_iff (F.stalkMap x).hom _).trans ?_
  rw [← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen a (F x)

/-- Part (b): `F⁻¹(D(a)) = X_{F^♯(a)}`. -/
theorem preimage_basicOpen (F : X ⟶ Spec A) (a : A) :
    F ⁻¹ᵁ PrimeSpectrum.basicOpen a = X.basicOpen (sharp F a) := by
  ext x
  exact (isUnit_germ_iff F a x).symm.trans (X.mem_basicOpen_top _ x).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The value of `F` on a section over `D(a)` coming from `A`. -/
theorem appLE_algebraMap (F : X ⟶ Spec A) (a b : A) (V : X.Opens)
    (e : V ≤ F ⁻¹ᵁ PrimeSpectrum.basicOpen a) :
    F.appLE (PrimeSpectrum.basicOpen a) V e (algebraMap A _ b) = res le_top (sharp F b) := by
  rw [IsAffineOpen.algebraMap_Spec_obj]
  change ((((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op) ≫
    F.appLE (PrimeSpectrum.basicOpen a) V e)) b = _
  rw [Category.assoc, Scheme.Hom.map_appLE]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Step 2. A morphism to `Spec A` is determined by its ring map. -/
theorem sharp_injective {F G : X ⟶ Spec A} (h : sharp F = sharp G) : F = G := by
  -- the continuous maps are equal
  have hb : F.base = G.base := by
    ext x
    refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
    have := (isUnit_germ_iff F a x).symm.trans (h ▸ isUnit_germ_iff G a x)
    exact not_iff_not.1 this
  -- the maps on sections over `D(a)` are equal, since `A_a` is a ring of fractions
  have hD : ∀ (a : A) (V : X.Opens) (e : V ≤ F ⁻¹ᵁ PrimeSpectrum.basicOpen a)
      (e' : V ≤ G ⁻¹ᵁ PrimeSpectrum.basicOpen a),
      F.appLE (PrimeSpectrum.basicOpen a) V e = G.appLE (PrimeSpectrum.basicOpen a) V e' := by
    intro a V e e'
    ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun b => ?_)
    exact (appLE_algebraMap F a b V e).trans ((h ▸ rfl : _ = _).trans
      (appLE_algebraMap G a b V e').symm)
  -- the sets `D(a)` are a base
  have hU : ∀ (U : (Spec A).Opens) (V : X.Opens) (e : V ≤ F ⁻¹ᵁ U) (e' : V ≤ G ⁻¹ᵁ U),
      F.appLE U V e = G.appLE U V e' := by
    intro U V e e'
    ext s
    let W : {a : A // PrimeSpectrum.basicOpen a ≤ U} → X.Opens := fun a =>
      V ⊓ F ⁻¹ᵁ PrimeSpectrum.basicOpen a.1
    refine section_ext W V (fun _ => inf_le_left) (fun x hx => ?_) fun a => ?_
    · obtain ⟨_, ⟨a, rfl⟩, hxa, hle⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (e hx) U.2
      exact Opens.mem_iSup.2 ⟨⟨a, hle⟩, hx, hxa⟩
    · have h1 : W a ≤ F ⁻¹ᵁ PrimeSpectrum.basicOpen a.1 := inf_le_right
      have h2 : W a ≤ G ⁻¹ᵁ PrimeSpectrum.basicOpen a.1 := by
        intro x hx
        have : F x ∈ PrimeSpectrum.basicOpen a.1 := h1 hx
        have e : F x = G x := congrArg (fun t => t x) hb
        rwa [e] at this
      have := congrArg (fun t => (Spec A).presheaf.map (homOfLE a.2).op ≫ t) (hD a.1 _ h1 h2)
      have this := (Scheme.Hom.map_appLE F h1 (homOfLE a.2).op).symm.trans
        (this.trans (Scheme.Hom.map_appLE G h2 (homOfLE a.2).op))
      change (F.appLE U V e ≫ X.presheaf.map (homOfLE inf_le_left).op) s =
        (G.appLE U V e' ≫ X.presheaf.map (homOfLE inf_le_left).op) s
      rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
      exact congrArg (fun t => t s) this
  refine Scheme.Hom.ext hb fun U => ?_
  have e : G ⁻¹ᵁ U ≤ F ⁻¹ᵁ U := by rw [hb]
  refine (hU U (G ⁻¹ᵁ U) e le_rfl).trans (Scheme.Hom.appLE_eq_app G)

/-- Step 3. Existence for an affine scheme. -/
theorem exists_of_isAffine [IsAffine X] (φ : A ⟶ Γ(X, ⊤)) : ∃ F : X ⟶ Spec A, sharp F = φ :=
  ⟨X.isoSpec.hom ≫ Spec.map φ, by
    rw [sharp_comp_specMap, sharp, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id,
      Category.comp_id]⟩

/-- Step 4. Existence: the morphisms on the affine open sets are glued. -/
theorem exists_sharp_eq (φ : A ⟶ Γ(X, ⊤)) : ∃ F : X ⟶ Spec A, sharp F = φ := by
  let U : {V : X.Opens // IsAffineOpen V ∧ V ≤ ⊤} → X.Opens := fun V => V.1
  have hU : ⨆ i, U i = ⊤ := iSup_affine_le ⊤
  have h1 : ∀ i, ∃ F : (U i).toScheme ⟶ Spec A, sharp F = φ ≫ (U i).ι.appTop := fun i =>
    haveI : IsAffine (U i) := i.2.1
    exists_of_isAffine _
  choose F hF using h1
  obtain ⟨f, hf, -⟩ := existsUnique_glue U hU F fun i j => by
    refine hom_ext_affine _ fun W hW hle => sharp_injective ?_
    simp only [sharp_comp, hF, Category.assoc, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι]
  refine ⟨f, ?_⟩
  ext a
  refine section_ext (fun i => (U i).ι ''ᵁ ⊤) ⊤ (fun _ => le_top) ?_ fun i => ?_
  · simp only [Scheme.Opens.ι_image_top]; exact hU.ge
  · have : sharp f ≫ (U i).ι.appTop = φ ≫ (U i).ι.appTop := by rw [← sharp_comp, hf, hF]
    exact congrArg (fun t => t a) this

/-- Part (a). -/
theorem sharp_bijective (X : Scheme.{u}) (A : CommRingCat.{u}) :
    Function.Bijective (sharp : (X ⟶ Spec A) → (A ⟶ Γ(X, ⊤))) :=
  ⟨fun _ _ => sharp_injective, exists_sharp_eq⟩

/-- The morphism to `Spec A` that belongs to a ring map. -/
noncomputable def ofRingHom (φ : A ⟶ Γ(X, ⊤)) : X ⟶ Spec A := (exists_sharp_eq φ).choose

@[simp] theorem sharp_ofRingHom (φ : A ⟶ Γ(X, ⊤)) : sharp (ofRingHom φ) = φ :=
  (exists_sharp_eq φ).choose_spec

/-- Step 5. `X` is affine if and only if the morphism `X ⟶ Spec Γ(X)` that belongs to the identity
is an isomorphism. -/
theorem isAffine_iff (X : Scheme.{u}) :
    (∃ A : CommRingCat.{u}, Nonempty (X ≅ Spec A)) ↔ IsIso (ofRingHom (𝟙 Γ(X, ⊤))) := by
  refine ⟨?_, fun h => ⟨Γ(X, ⊤), ⟨asIso (ofRingHom (𝟙 Γ(X, ⊤)))⟩⟩⟩
  rintro ⟨A, ⟨e⟩⟩
  -- the morphism of `Spec A` is the identity, up to the identification `Γ(Spec A) = A`
  have h : ofRingHom (𝟙 Γ(X, ⊤)) =
      e.hom ≫ Spec.map (e.inv.appTop ≫ (Scheme.ΓSpecIso A).hom) := by
    apply sharp_injective
    rw [sharp_ofRingHom, sharp_comp, sharp_specMap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_appTop, e.hom_inv_id,
      Scheme.Hom.id_appTop]
  have h1 : IsIso e.inv.appTop := ⟨e.hom.appTop, by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop], by
    rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]⟩
  rw [h]
  infer_instance

/-- Certifies `geo.schemes.functor.proof`. -/
theorem main (X : Scheme.{u}) (A : CommRingCat.{u}) :
    -- (a)
    Function.Bijective (sharp : (X ⟶ Spec A) → (A ⟶ Γ(X, ⊤))) ∧
    -- (b)
    (∀ (F : X ⟶ Spec A) (a : A), F ⁻¹' {p : Spec A | a ∉ p.asIdeal} =
      {x | IsUnit (X.presheaf.germ ⊤ x trivial (sharp F a))}) ∧
    -- (c)
    (∀ (Y : Scheme.{u}) (G : Y ⟶ X) (F : X ⟶ Spec A), sharp (G ≫ F) = sharp F ≫ G.appTop) ∧
    (∀ (B : CommRingCat.{u}) (ψ : B ⟶ A) (F : X ⟶ Spec A),
      sharp (F ≫ Spec.map ψ) = ψ ≫ sharp F) ∧
    -- the last claims
    (∀ B : CommRingCat.{u}, Function.Bijective (Spec.map : (A ⟶ B) → (Spec B ⟶ Spec A))) ∧
    (∃! c : X ⟶ Spec Γ(X, ⊤), sharp c = 𝟙 _) ∧
    ∀ c : X ⟶ Spec Γ(X, ⊤), sharp c = 𝟙 _ →
      ((∃ A : CommRingCat.{u}, Nonempty (X ≅ Spec A)) ↔ IsIso c) := by
  refine ⟨sharp_bijective X A, fun F a => Set.ext fun x => (isUnit_germ_iff F a x).symm,
    fun _ G F => sharp_comp G F, fun _ ψ F => sharp_comp_specMap F ψ, fun B => ⟨?_, ?_⟩,
    ⟨ofRingHom (𝟙 _), sharp_ofRingHom _, fun c hc => sharp_injective (by simp [hc])⟩,
    fun c hc => ?_⟩
  · intro φ ψ h
    have := congrArg sharp h
    rwa [sharp_specMap, sharp_specMap, cancel_mono] at this
  · intro F
    refine ⟨sharp F ≫ (Scheme.ΓSpecIso B).hom, sharp_injective ?_⟩
    rw [sharp_specMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [isAffine_iff, sharp_injective (hc.trans (sharp_ofRingHom _).symm)]

end Arche.Lessons.Schemes.Functor
