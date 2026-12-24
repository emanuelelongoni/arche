import Arche.Lessons.Schemes.FibreProduct
import Arche.Lessons.Schemes.ClosedImmersions
import Arche.Lessons.Schemes.ProjectiveLine

/-!
# Separated schemes

Certificate for `geo.schemes.separated.proof`. The fibre product `X ×_A X` is any pullback square;
it exists by the certificate of `geo.schemes.fibre-product`. Mathlib's `IsSeparated` is not used.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct Arche.Lessons.Schemes.Defs
  Arche.Lessons.Schemes.Functor Arche.Lessons.Schemes.ClosedImmersions

namespace Arche.Lessons.Schemes.Separated

variable {A : Type u} [CommRing A] {X P : Scheme.{u}}

/-- `X` is separated over `A`: the diagonal `Δ : X ⟶ X ×_A X` is a closed immersion. -/
def IsSep (s : X ⟶ Spec (.of A)) : Prop :=
  ∃ (P : Scheme.{u}) (π₁ π₂ : P ⟶ X) (_ : IsPullback π₁ π₂ s s) (Δ : X ⟶ P),
    Δ ≫ π₁ = 𝟙 X ∧ Δ ≫ π₂ = 𝟙 X ∧ IsClosedImm Δ

/-! ### Closed immersions and isomorphisms, restrictions -/

theorem comp_iso {Z Y Y' : Scheme.{u}} {F : Z ⟶ Y} (h : IsClosedImm F) (e : Y ⟶ Y') [IsIso e] :
    IsClosedImm (F ≫ e) := by
  rw [isClosedImm_iff] at h ⊢; infer_instance

theorem iso_comp {Z Z' Y : Scheme.{u}} {F : Z ⟶ Y} (h : IsClosedImm F) (e : Z' ⟶ Z) [IsIso e] :
    IsClosedImm (e ≫ F) := by
  rw [isClosedImm_iff] at h ⊢; infer_instance

/-- The choice of the fibre product does not matter. -/
theorem isSep_iff {s : X ⟶ Spec (.of A)} {π₁ π₂ : P ⟶ X} (h : IsPullback π₁ π₂ s s) {Δ : X ⟶ P}
    (h1 : Δ ≫ π₁ = 𝟙 X) (h2 : Δ ≫ π₂ = 𝟙 X) : IsSep s ↔ IsClosedImm Δ := by
  refine ⟨?_, fun hΔ => ⟨P, π₁, π₂, h, Δ, h1, h2, hΔ⟩⟩
  rintro ⟨P', ρ₁, ρ₂, h', Δ', h1', h2', hΔ'⟩
  have : Δ = Δ' ≫ (h'.isoIsPullback _ _ h).hom := h.hom_ext (by simp [h1, h1']) (by simp [h2, h2'])
  rw [this]
  exact comp_iso hΔ' _

theorem surjective_stalkMap_restrict {Z Y : Scheme.{u}} (F : Z ⟶ Y) (O : Y.Opens)
    (z : (F ⁻¹ᵁ O).toScheme) :
    Function.Surjective ((F ∣_ O).stalkMap z) ↔ Function.Surjective (F.stalkMap z.1) := by
  exact (MorphismProperty.surjective CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap F O z)

/-- Step 2. Whether a morphism is a closed immersion can be tested on an open cover of the
target. -/
theorem isClosedImm_iff_cover {Z Y : Scheme.{u}} (F : Z ⟶ Y) {ι : Type*} (O : ι → Y.Opens)
    (hO : ⨆ i, O i = ⊤) : IsClosedImm F ↔ ∀ i, IsClosedImm (F ∣_ O i) := by
  have hb : ∀ i, ⇑(F ∣_ O i) = (O i).1.restrictPreimage F := fun i => by
    ext1 z; exact Subtype.ext (morphismRestrict_base_coe F (O i) z)
  have ht := (show IsOpenCover O from hO).isClosedEmbedding_iff_restrictPreimage F.continuous
  constructor
  · intro h i
    refine ⟨?_, fun z => (surjective_stalkMap_restrict F _ z).2 (h.2 z.1)⟩
    rw [hb]; exact ht.1 h.1 i
  · intro h
    refine ⟨ht.2 fun i => by rw [← hb]; exact (h i).1, fun z => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hO.ge (trivial : F z ∈ ⊤))
    exact (surjective_stalkMap_restrict F (O i) ⟨z, hi⟩).1 ((h i).2 _)

/-! ### The ring map `O(U) ⊗ O(V) → O(U ∩ V)` -/

/-- The sections over `U` as an `A`-algebra. -/
noncomputable abbrev alg (s : X ⟶ Spec (.of A)) (U : X.Opens) : Algebra A Γ(X, U) :=
  ((res le_top).comp (sharp s).hom).toAlgebra

/-- The ring `O(U) ⊗_A O(V)`. -/
noncomputable abbrev Ten (s : X ⟶ Spec (.of A)) (U V : X.Opens) : Type u :=
  letI := alg s U
  letI := alg s V
  Γ(X, U) ⊗[A] Γ(X, V)

/-- The element `a ⊗ b`. -/
noncomputable abbrev tm (s : X ⟶ Spec (.of A)) {U V : X.Opens} (a : Γ(X, U)) (b : Γ(X, V)) :
    Ten s U V :=
  letI := alg s U
  letI := alg s V
  a ⊗ₜ[A] b

noncomputable instance (s : X ⟶ Spec (.of A)) (U V : X.Opens) : CommRing (Ten s U V) :=
  letI := alg s U
  letI := alg s V
  inferInstanceAs (CommRing (Γ(X, U) ⊗[A] Γ(X, V)))

theorem exists_mulMap (s : X ⟶ Spec (.of A)) {U V O : X.Opens} (hU : O ≤ U) (hV : O ≤ V) :
    ∃ μ : Ten s U V →+* Γ(X, O), ∀ a b, μ (tm s a b) = res hU a * res hV b := by
  let _ := alg s U
  let _ := alg s V
  obtain ⟨μ, ⟨h1, h2⟩, -⟩ := ProductAffine.existsUnique_ringHom (A := A) (res hU : Γ(X, U) →+* _)
    (res hV : Γ(X, V) →+* _) (fun a => by
      change res hU (res le_top _) = res hV (res le_top _)
      rw [res_res, res_res])
  refine ⟨μ, fun a b => ?_⟩
  rw [← h1, ← h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The ring map `O(U) ⊗_A O(V) → O(O)`, `a ⊗ b ↦ a|_O b|_O`, for `O ⊆ U ∩ V`. -/
noncomputable def mulMap (s : X ⟶ Spec (.of A)) {U V O : X.Opens} (hU : O ≤ U) (hV : O ≤ V) :
    Ten s U V →+* Γ(X, O) := (exists_mulMap s hU hV).choose

theorem mulMap_tm (s : X ⟶ Spec (.of A)) {U V O : X.Opens} (hU : O ≤ U) (hV : O ≤ V) (a : Γ(X, U))
    (b : Γ(X, V)) : mulMap s hU hV (tm s a b) = res hU a * res hV b :=
  (exists_mulMap s hU hV).choose_spec a b

/-- The ring map of the inclusion of `O` in an affine open set `U` is the restriction. -/
theorem sharp_homOfLE {U O : X.Opens} (aU : IsAffineOpen U) (h : O ≤ U) :
    sharp (X.homOfLE h ≫ aU.isoSpec.hom) = CommRingCat.ofHom (res h) ≫ O.topIso.inv := by
  rw [sharp_comp, sharp, aU.isoSpec_hom_appTop, Iso.inv_hom_id_assoc, Scheme.homOfLE_appTop]
  change X.presheaf.map _ ≫ X.presheaf.map _ = X.presheaf.map _ ≫ X.presheaf.map _
  exact (X.presheaf.map_comp _ _).symm.trans ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans
    (X.presheaf.map_comp _ _))

theorem isoSpec_specMap (s : X ⟶ Spec (.of A)) {U : X.Opens} (aU : IsAffineOpen U) :
    aU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ((res le_top).comp (sharp s).hom)) =
      U.ι ≫ s := by
  apply sharp_injective
  have h := sharp_homOfLE aU (le_refl U)
  rw [Scheme.homOfLE_rfl, Category.id_comp] at h
  rw [sharp_comp_specMap, h, sharp_comp, Scheme.Opens.ι_appTop]
  change (sharp s ≫ X.presheaf.map _) ≫ X.presheaf.map _ ≫ X.presheaf.map _ = _
  rw [Category.assoc, ← X.presheaf.map_comp, ← X.presheaf.map_comp]
  rfl

/-- Step 1. The part of `X ×_A X` over affine `U` and `V` is `Spec (O(U) ⊗_A O(V))`. -/
theorem exists_iso {s : X ⟶ Spec (.of A)} {π₁ π₂ : P ⟶ X} (h : IsPullback π₁ π₂ s s)
    {U V : X.Opens} (aU : IsAffineOpen U) (aV : IsAffineOpen V) :
    ∃ e : (π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V).toScheme ≅ Spec (.of (Ten s U V)),
      (letI := alg s U; letI := alg s V
       e.hom ≫ Spec.map (CommRingCat.ofHom (ProductAffine.inl A Γ(X, U) Γ(X, V)))) =
        π₁.resLE U _ inf_le_left ≫ aU.isoSpec.hom ∧
      (letI := alg s U; letI := alg s V
       e.hom ≫ Spec.map (CommRingCat.ofHom (ProductAffine.inr A Γ(X, U) Γ(X, V)))) =
        π₂.resLE V _ inf_le_right ≫ aV.isoSpec.hom := by
  have h1 := FibreProduct.isPullback_open h (U := U) (V := V) (W := ⊤) le_top le_top
  let _ := alg s U
  let _ := alg s V
  have h2 := ProductAffine.isPullback (A := A) (B := Γ(X, U)) (C := Γ(X, V))
  have h3 := h1.of_iso (Iso.refl _) aU.isoSpec aV.isoSpec (Scheme.topIso _)
    (fst' := π₁.resLE U _ inf_le_left ≫ aU.isoSpec.hom)
    (snd' := π₂.resLE V _ inf_le_right ≫ aV.isoSpec.hom)
    (f' := Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, U))))
    (g' := Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, V))))
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Scheme.Hom.resLE_comp_ι s le_top).trans (isoSpec_specMap s aU).symm)
    ((Scheme.Hom.resLE_comp_ι s le_top).trans (isoSpec_specMap s aV).symm)
  exact ⟨h3.isoIsPullback _ _ h2, h3.isoIsPullback_hom_fst _ _ h2, h3.isoIsPullback_hom_snd _ _ h2⟩

/-- Step 1. `U ∩ V ⟶ P` is a closed immersion if and only if `U ∩ V` is affine and
`O(U) ⊗_A O(V) → O(U ∩ V)` is surjective. -/
theorem restrict_iff {s : X ⟶ Spec (.of A)} {π₁ π₂ : P ⟶ X} (h : IsPullback π₁ π₂ s s) {Δ : X ⟶ P}
    (h1 : Δ ≫ π₁ = 𝟙 X) (h2 : Δ ≫ π₂ = 𝟙 X) {U V : X.Opens} (aU : IsAffineOpen U)
    (aV : IsAffineOpen V) :
    Δ ⁻¹ᵁ (π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V) = U ⊓ V ∧
    (IsClosedImm (Δ ∣_ (π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V)) ↔ IsAffineOpen (U ⊓ V) ∧
      Function.Surjective (mulMap s (inf_le_left : U ⊓ V ≤ U) inf_le_right)) := by
  have hpre : Δ ⁻¹ᵁ (π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V) = U ⊓ V := by
    rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h1, h2]
    rfl
  refine ⟨hpre, ?_⟩
  have hsub : ∀ (O : X.Opens) (hO : O = U ⊓ V), (IsAffineOpen (U ⊓ V) ∧
      Function.Surjective (mulMap s (inf_le_left : U ⊓ V ≤ U) inf_le_right)) ↔
      (IsAffineOpen O ∧ Function.Surjective (mulMap s (hO.le.trans inf_le_left : O ≤ U)
        (hO.le.trans inf_le_right : O ≤ V))) := by
    rintro _ rfl; rfl
  rw [hsub _ hpre]
  set O := Δ ⁻¹ᵁ (π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V)
  have hU : O ≤ U := hpre.le.trans inf_le_left
  have hV : O ≤ V := hpre.le.trans inf_le_right
  obtain ⟨e, he1, he2⟩ := exists_iso h aU aV
  let D : O.toScheme ⟶ Spec (.of (Ten s U V)) := (Δ ∣_ (π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V)) ≫ e.hom
  -- the ring map of `D` is the map in the claim
  have hD : sharp D = CommRingCat.ofHom (mulMap s hU hV) ≫ O.topIso.inv := by
    let _ := alg s U
    let _ := alg s V
    have e1 : D ≫ Spec.map (CommRingCat.ofHom (ProductAffine.inl A Γ(X, U) Γ(X, V))) =
        X.homOfLE hU ≫ aU.isoSpec.hom := by
      rw [Category.assoc, he1, ← Category.assoc]
      congr 1
      rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc, h1,
        Category.comp_id, Scheme.homOfLE_ι]
    have e2 : D ≫ Spec.map (CommRingCat.ofHom (ProductAffine.inr A Γ(X, U) Γ(X, V))) =
        X.homOfLE hV ≫ aV.isoSpec.hom := by
      rw [Category.assoc, he2, ← Category.assoc]
      congr 1
      rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc, h2,
        Category.comp_id, Scheme.homOfLE_ι]
    have e1' := congrArg sharp e1
    have e2' := congrArg sharp e2
    rw [sharp_comp_specMap, sharp_homOfLE] at e1' e2'
    ext1
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have hab : a ⊗ₜ[A] b = (a ⊗ₜ[A] (1 : Γ(X, V))) * ((1 : Γ(X, U)) ⊗ₜ[A] b) := by simp
      have r1 := congrArg (fun φ => φ a) e1'
      have r2 := congrArg (fun φ => φ b) e2'
      have r3 := congrArg O.topIso.inv (mulMap_tm s hU hV a b)
      refine Eq.trans ?_ r3.symm
      rw [hab]
      refine (map_mul (sharp D).hom _ _).trans ?_
      refine Eq.trans ?_ (map_mul O.topIso.inv.hom _ _).symm
      exact congrArg₂ (· * ·) r1 r2
  have hbij : Function.Bijective O.topIso.inv :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hsurj : Function.Surjective (sharp D) ↔ Function.Surjective (mulMap s hU hV) := by
    rw [hD]
    exact ⟨fun h => (Function.Surjective.of_comp_iff' hbij _).1 h, fun h => hbij.2.comp h⟩
  rw [← hsurj]
  constructor
  · intro hc
    have := (ClosedImmersions.main (.of (Ten s U V))).2.1 _ D (comp_iso hc e.hom)
    exact ⟨this.2.1, this.2.2⟩
  · rintro ⟨hO, hs⟩
    have : IsAffine O.toScheme := hO
    have hc := (specMap_isClosedImm (sharp D) hs).1
    have hD' : D = O.toScheme.isoSpec.hom ≫ Spec.map (sharp D) := by
      apply sharp_injective
      rw [sharp_comp_specMap]
      have : sharp O.toScheme.isoSpec.hom = 𝟙 _ := by
        rw [sharp, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
      rw [this, Category.comp_id]
    have h3 : IsClosedImm D := by rw [hD']; exact iso_comp hc _
    have := comp_iso h3 e.inv
    rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at this

/-- Step 2, part (a). -/
theorem isSep_iff_cover (s : X ⟶ Spec (.of A)) {ι : Type*} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) (aU : ∀ i, IsAffineOpen (U i)) :
    IsSep s ↔ ∀ i j, IsAffineOpen (U i ⊓ U j) ∧
      Function.Surjective (mulMap s (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right) := by
  obtain ⟨P, π₁, π₂, h⟩ := FibreProduct.hasFP s s
  let Δ := h.lift (𝟙 X) (𝟙 X) rfl
  have h1 : Δ ≫ π₁ = 𝟙 X := h.lift_fst _ _ _
  have h2 : Δ ≫ π₂ = 𝟙 X := h.lift_snd _ _ _
  have hcov : ⨆ p : ι × ι, (π₁ ⁻¹ᵁ U p.1 ⊓ π₂ ⁻¹ᵁ U p.2) = ⊤ := by
    refine top_le_iff.1 fun z _ => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (trivial : π₁ z ∈ ⊤))
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (trivial : π₂ z ∈ ⊤))
    exact Opens.mem_iSup.2 ⟨(i, j), hi, hj⟩
  rw [isSep_iff h h1 h2, isClosedImm_iff_cover Δ _ hcov, Prod.forall]
  exact forall₂_congr fun i j => (restrict_iff h h1 h2 (aU i) (aU j)).2

/-- The condition for a pair `(U, U)`: `a ⊗ 1` goes to `a`. -/
theorem mulMap_self (s : X ⟶ Spec (.of A)) (U : X.Opens) :
    Function.Surjective (mulMap s (inf_le_left : U ⊓ U ≤ U) inf_le_right) := by
  intro r
  refine ⟨tm s (res (le_inf le_rfl le_rfl) r) 1, ?_⟩
  rw [mulMap_tm, map_one, mul_one, res_res, res_self]

/-- Part (b) for affine schemes. -/
theorem isSep_of_isAffine [IsAffine X] (s : X ⟶ Spec (.of A)) : IsSep s := by
  refine (isSep_iff_cover s (fun _ : Unit => ⊤) (by simp) fun _ => isAffineOpen_top X).2
    fun _ _ => ⟨?_, mulMap_self s ⊤⟩
  rw [inf_top_eq]; exact isAffineOpen_top X

/-- The condition for `(U, V)` gives the condition for `(V, U)`. -/
theorem mulMap_swap (s : X ⟶ Spec (.of A)) {U V : X.Opens}
    (h : Function.Surjective (mulMap s (inf_le_left : U ⊓ V ≤ U) inf_le_right)) :
    Function.Surjective (mulMap s (inf_le_left : V ⊓ U ≤ V) inf_le_right) := by
  have hle : V ⊓ U ≤ U ⊓ V := (inf_comm _ _).le
  have hz : ∀ z : Ten s U V, ∃ z' : Ten s V U,
      mulMap s (inf_le_left : V ⊓ U ≤ V) inf_le_right z' =
        res hle (mulMap s (inf_le_left : U ⊓ V ≤ U) inf_le_right z) := by
    let _ := alg s U
    let _ := alg s V
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx, hy, map_add, map_add]⟩
    | tmul a b =>
      refine ⟨tm s b a, ?_⟩
      have h1 := congrArg (res hle) (mulMap_tm s (inf_le_left : U ⊓ V ≤ U) inf_le_right a b)
      refine Eq.trans ?_ h1.symm
      rw [mulMap_tm, map_mul, res_res, res_res, mul_comm]
  intro r
  obtain ⟨z, hz1⟩ := h (res (inf_comm _ _).le r)
  obtain ⟨z', hz'⟩ := hz z
  exact ⟨z', by rw [hz', hz1, res_res, res_self]⟩

open Polynomial in
open scoped LaurentPolynomial in
open LaurentPolynomial hiding C in
/-- For the two pieces of the projective line `O(U) ⊗_A O(V) → O(U ∩ V)` is surjective: the ring
`A[x, x⁻¹]` is generated by the images of `x` and `y`. -/
theorem P1_surjective (A : Type u) [CommRing A] :
    Function.Surjective (mulMap (ProjectiveLine.toSpec A)
      (inf_le_left : (ProjectiveLine.iU A).opensRange ⊓ (ProjectiveLine.iV A).opensRange ≤ _)
      inf_le_right) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, e1, e2⟩ := ProjectiveLine.transition A
  set μ := mulMap (ProjectiveLine.toSpec A)
    (inf_le_left : (ProjectiveLine.iU A).opensRange ⊓ (ProjectiveLine.iV A).opensRange ≤ _)
    inf_le_right with hμ
  have hp : ∀ p q : A[X], ∃ z, γ (μ z) = toLaurent p * ProjectiveLine.toLaurentInv A q := by
    intro p q
    obtain ⟨a, rfl⟩ := hα.2 p
    obtain ⟨b, rfl⟩ := hβ.2 q
    exact ⟨tm _ a b, by rw [hμ, mulMap_tm, map_mul, e1, e2]⟩
  have key : ∀ w : A[T;T⁻¹], ∃ z, γ (μ z) = w := by
    intro w
    induction w using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨x, hx⟩ := hp
      obtain ⟨y, hy⟩ := hq
      exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
    | C_mul_T n a =>
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · obtain ⟨z, hz⟩ := hp (C a * X ^ m) 1
        exact ⟨z, by rw [hz, map_one, mul_one, map_mul, toLaurent_C, toLaurent_X_pow]⟩
      · obtain ⟨z, hz⟩ := hp (C a) (X ^ m)
        refine ⟨z, hz.trans ?_⟩
        rw [toLaurent_C]
        change _ * invert (toLaurent (X ^ m)) = _
        rw [toLaurent_X_pow, invert_T]
  intro r
  obtain ⟨z, hz⟩ := key (γ r)
  exact ⟨z, hγ.1 hz⟩

/-- Part (b) for the projective line. -/
theorem isSep_P1 (A : Type u) [CommRing A] : IsSep (ProjectiveLine.toSpec A) := by
  let G := ProjectiveLine.glued A
  let U : Bool → (ProjectiveLine.P1 A).Opens := fun b =>
    bif b then (ProjectiveLine.iU A).opensRange else (ProjectiveLine.iV A).opensRange
  have hU : ⨆ b, U b = ⊤ := top_le_iff.1 fun x _ => (G.cover x).elim
    (fun h => Opens.mem_iSup.2 ⟨true, h⟩) fun h => Opens.mem_iSup.2 ⟨false, h⟩
  have aU : ∀ b, IsAffineOpen (U b) := by
    rintro (_ | _)
    · exact isAffineOpen_opensRange (ProjectiveLine.iV A)
    · exact isAffineOpen_opensRange (ProjectiveLine.iU A)
  have a1 : IsAffineOpen (U true ⊓ U false) := by
    have := isAffineOpen_opensRange (ProjectiveLine.incl A ≫ G.i)
    rwa [show (ProjectiveLine.incl A ≫ G.i).opensRange = U true ⊓ U false from
      Opens.ext G.inter.symm] at this
  have h1 := P1_surjective A
  refine (isSep_iff_cover _ U hU aU).2 ?_
  rintro (_ | _) (_ | _)
  · exact ⟨by rw [inf_idem]; exact aU false, mulMap_self _ _⟩
  · exact ⟨by rw [inf_comm]; exact a1, mulMap_swap _ h1⟩
  · exact ⟨a1, h1⟩
  · exact ⟨by rw [inf_idem]; exact aU true, mulMap_self _ _⟩

/-- Part (c). -/
theorem isAffineOpen_inf {s : X ⟶ Spec (.of A)} (hs : IsSep s) {U V : X.Opens}
    (aU : IsAffineOpen U) (aV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  obtain ⟨P, π₁, π₂, h, Δ, h1, h2, hΔ⟩ := hs
  have := (isClosedImm_iff_cover Δ
    (fun b : Bool => bif b then π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V else ⊤) (by simp [iSup_bool_eq])).1 hΔ true
  exact ((restrict_iff h h1 h2 aU aV).2.1 this).1

/-- Certifies `geo.schemes.separated.proof`: for every `A` and every scheme `X` over `A` the
meaning of the definition for each choice of the fibre product, and parts (a), (b), (c). -/
theorem main (A : Type u) [CommRing A] :
    (∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of A)),
      -- the definition does not depend on the choice of the fibre product
      (∀ (P : Scheme.{u}) (π₁ π₂ : P ⟶ X), IsPullback π₁ π₂ s s → ∃ Δ : X ⟶ P,
        Δ ≫ π₁ = 𝟙 X ∧ Δ ≫ π₂ = 𝟙 X ∧ (IsSep s ↔ IsClosedImm Δ)) ∧
      -- (a)
      (∀ (ι : Type u) (U : ι → X.Opens), ⨆ i, U i = ⊤ → (∀ i, IsAffineOpen (U i)) →
        (IsSep s ↔ ∀ i j, IsAffineOpen (U i ⊓ U j) ∧ ∃ μ : Ten s (U i) (U j) →+* Γ(X, U i ⊓ U j),
          (∀ a b, μ (tm s a b) = res inf_le_left a * res inf_le_right b) ∧
          Function.Surjective μ)) ∧
      -- (b)
      (IsAffine X → IsSep s) ∧
      -- (c)
      (IsSep s → ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))) ∧
    IsSep (ProjectiveLine.toSpec A) := by
  refine ⟨fun X s => ⟨fun P π₁ π₂ h => ⟨h.lift (𝟙 X) (𝟙 X) rfl, h.lift_fst _ _ _, h.lift_snd _ _ _,
    isSep_iff h (h.lift_fst _ _ _) (h.lift_snd _ _ _)⟩, fun ι U hU aU => ?_,
    fun _ => isSep_of_isAffine s, fun hs U V aU aV => isAffineOpen_inf hs aU aV⟩, isSep_P1 A⟩
  rw [isSep_iff_cover s U hU aU]
  refine forall₂_congr fun i j => and_congr_right fun _ =>
    ⟨fun h => ⟨_, mulMap_tm s _ _, h⟩, fun ⟨μ, h1, h2⟩ => ?_⟩
  -- the ring map is determined by its values on the elements `a ⊗ b`
  have : μ = mulMap s inf_le_left inf_le_right := by
    let _ := alg s (U i)
    let _ := alg s (U j)
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b => exact (h1 a b).trans (mulMap_tm s _ _ a b).symm
  rwa [← this]

end Arche.Lessons.Schemes.Separated
