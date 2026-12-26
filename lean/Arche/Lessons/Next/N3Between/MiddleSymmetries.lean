import Arche.Lessons.Galois.Correspondence
import Arche.Lessons.Galois.NormalSubgroups

/-!
# The symmetries and the copies of a field in between

Certifies `fld.between.middle-symmetries.proof`. The group `G` is `L ≃ₐ[K] L`, the field `M = L^H` is
`fixedField H`, and `σ(M)` is `M.map σ`.
-/

namespace Arche.Lessons.Next.N3Between.MiddleSymmetries

open IntermediateField Module Subgroup

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The restriction of `σ` to `M`, an embedding of `M` into `L`. -/
def shadow (M : IntermediateField K L) (σ : L ≃ₐ[K] L) : M →ₐ[K] L := σ.toAlgHom.comp M.val

@[simp] theorem shadow_apply (M : IntermediateField K L) (σ : L ≃ₐ[K] L) (x : M) :
    shadow M σ x = σ x := rfl

/-- The image of the restriction is `σ(M)`. -/
theorem mem_map (M : IntermediateField K L) (σ : L ≃ₐ[K] L) (y : L) :
    y ∈ M.map σ.toAlgHom ↔ ∃ x : M, σ x = y :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x, x.2, h⟩⟩

variable [FiniteDimensional K L] [IsGalois K L] (H : Subgroup (L ≃ₐ[K] L))

/-- The cited correspondence: the elements that fix `L^H` form `H`. -/
theorem fixes : (fixedField H).fixingSubgroup = H := Galois.Correspondence.correspondence.1 H

theorem mem_iff (σ : L ≃ₐ[K] L) : σ ∈ H ↔ ∀ x ∈ fixedField H, σ x = x := by
  have h := IntermediateField.mem_fixingSubgroup_iff (fixedField H) σ
  rwa [fixes] at h

/-- Step 1. `σ` and `τ` agree on `M` exactly if `τ⁻¹σ ∈ H`. -/
theorem agree (σ τ : L ≃ₐ[K] L) :
    shadow (fixedField H) τ = shadow (fixedField H) σ ↔ τ⁻¹ * σ ∈ H := by
  rw [mem_iff]
  constructor
  · intro h x hx
    have := DFunLike.congr_fun h ⟨x, hx⟩
    change τ.symm (σ x) = x
    rw [AlgEquiv.symm_apply_eq]
    exact this.symm
  · intro h
    refine AlgHom.ext fun x => ?_
    have : τ.symm (σ x) = x := h x x.2
    exact ((AlgEquiv.symm_apply_eq τ).mp this).symm

/-- Step 1. The map from the cosets to the embeddings. -/
def ofCoset : ((L ≃ₐ[K] L) ⧸ H) → (fixedField H →ₐ[K] L) :=
  Quotient.lift (shadow (fixedField H)) fun σ τ h =>
    (agree H τ σ).mpr (QuotientGroup.leftRel_apply.mp h)

/-- Step 1, part (a). It is injective, there are `[G : H] = [M : K]` cosets, and there are not more
embeddings. -/
theorem ofCoset_bijective : Function.Bijective (ofCoset H) := by
  have inj : Function.Injective (ofCoset H) := by
    rintro ⟨σ⟩ ⟨τ⟩ h
    exact QuotientGroup.eq.mpr ((agree H τ σ).mp h)
  refine inj.bijective_of_nat_card_le ?_
  rw [← index_eq_card, ← (Galois.Correspondence.correspondence.2.2.2.2 H).2.2]
  exact card_algHom_le_finrank K (fixedField H) L

/-- Every embedding of `M` is the restriction of an element of `G`. -/
theorem extends_ (φ : fixedField H →ₐ[K] L) : ∃ σ : L ≃ₐ[K] L, ∀ x : fixedField H, σ x = φ x := by
  obtain ⟨⟨σ⟩, h⟩ := (ofCoset_bijective H).2 φ
  exact ⟨σ, fun x => DFunLike.congr_fun h x⟩

/-- Step 2. `σ(L^H)` is the field of `σHσ⁻¹`. -/
theorem image (σ : L ≃ₐ[K] L) :
    (fixedField H).map σ.toAlgHom = fixedField (H.map (MulAut.conj σ).toMonoidHom) := by
  have h := Galois.NormalSubgroups.conjugate (fixedField H) σ
  rw [fixes] at h
  rw [← Galois.Correspondence.correspondence.2.1 ((fixedField H).map σ.toAlgHom), h]
  rfl

/-- A subgroup is determined by its field. -/
theorem determined {H H' : Subgroup (L ≃ₐ[K] L)} (h : fixedField H = fixedField H') : H = H' :=
  Galois.Correspondence.correspondence.1.injective h

/-- Step 2, part (b). -/
theorem isomorphic (H' : Subgroup (L ≃ₐ[K] L)) :
    Nonempty (fixedField H ≃ₐ[K] fixedField H') ↔
      ∃ σ : L ≃ₐ[K] L, H' = H.map (MulAut.conj σ).toMonoidHom := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨σ, hσ⟩ := extends_ H ((fixedField H').val.comp φ.toAlgHom)
    refine ⟨σ, determined ?_⟩
    rw [← image]
    ext y
    rw [mem_map]
    constructor
    · intro hy
      refine ⟨φ.symm ⟨y, hy⟩, (hσ _).trans ?_⟩
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
    · rintro ⟨x, rfl⟩
      rw [hσ]
      exact (φ x).2
  · rintro ⟨σ, rfl⟩
    exact ⟨((fixedField H).equivMap σ.toAlgHom).trans (equivOfEq (image H σ))⟩

/-- Step 3. `σ(M) = M` exactly if `σHσ⁻¹ = H`. -/
theorem stable (σ : L ≃ₐ[K] L) : (fixedField H).map σ.toAlgHom = fixedField H ↔
    σ ∈ normalizer (H : Set (L ≃ₐ[K] L)) := by
  rw [mem_normalizer_iff_map_conj_eq, image]
  exact ⟨determined, fun h => congrArg _ h⟩

/-- Step 3. The restriction of an element of `N` to `M`. -/
noncomputable def restrict : normalizer (H : Set (L ≃ₐ[K] L)) →*
    (fixedField H ≃ₐ[K] fixedField H) where
  toFun σ := ((fixedField H).equivMap σ.1.toAlgHom).trans (equivOfEq ((stable H σ.1).mpr σ.2))
  map_one' := AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => Subtype.ext rfl

theorem restrict_apply (σ : normalizer (H : Set (L ≃ₐ[K] L))) (x : fixedField H) :
    (restrict H σ x : L) = σ.1 x := rfl

/-- Step 3. The kernel is `H`. -/
theorem restrict_ker : (restrict H).ker = H.subgroupOf (normalizer (H : Set (L ≃ₐ[K] L))) := by
  ext σ
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_iff]
  exact ⟨fun h x hx => by
      have := congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)
      exact this,
    fun h => AlgEquiv.ext fun x => Subtype.ext (h x x.2)⟩

/-- Step 3. An automorphism of `M` is an embedding with the image `M`, so it is a restriction. -/
theorem restrict_surjective : Function.Surjective (restrict H) := by
  intro φ
  obtain ⟨σ, hσ⟩ := extends_ H ((fixedField H).val.comp φ.toAlgHom)
  have hN : σ ∈ normalizer (H : Set (L ≃ₐ[K] L)) := by
    rw [← stable]
    ext y
    rw [mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hσ]
      exact (φ x).2
    · intro hy
      exact ⟨φ.symm ⟨y, hy⟩, (hσ _).trans (congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩))⟩
  exact ⟨⟨σ, hN⟩, AlgEquiv.ext fun x => Subtype.ext (hσ x)⟩

/-- Step 4. `σ(M) = τ(M)` exactly if `σN = τN`. -/
theorem same_copy (σ τ : L ≃ₐ[K] L) :
    (fixedField H).map τ.toAlgHom = (fixedField H).map σ.toAlgHom ↔
      τ⁻¹ * σ ∈ normalizer (H : Set (L ≃ₐ[K] L)) := by
  rw [← stable]
  have e : (fixedField H).map (τ⁻¹ * σ).toAlgHom =
      ((fixedField H).map σ.toAlgHom).map (τ⁻¹).toAlgHom := by
    rw [IntermediateField.map_map]; rfl
  have e' : ((fixedField H).map τ.toAlgHom).map (τ⁻¹).toAlgHom = fixedField H := by
    rw [IntermediateField.map_map]
    ext y
    rw [show (τ⁻¹).toAlgHom.comp τ.toAlgHom = AlgHom.id K L from
      AlgHom.ext fun x => τ.symm_apply_apply x, IntermediateField.map_id]
  rw [e]
  constructor
  · intro h; rw [← h, e']
  · intro h
    exact IntermediateField.map_injective (τ⁻¹).toAlgHom (e'.trans h.symm)

/-- Step 4. So there are `[G : N]` copies. -/
theorem card_copies : Nat.card {F : IntermediateField K L // ∃ σ : L ≃ₐ[K] L,
    F = (fixedField H).map σ.toAlgHom} = (normalizer (H : Set (L ≃ₐ[K] L))).index := by
  rw [index_eq_card]
  symm
  let f : ((L ≃ₐ[K] L) ⧸ normalizer (H : Set (L ≃ₐ[K] L))) →
      {F : IntermediateField K L // ∃ σ : L ≃ₐ[K] L, F = (fixedField H).map σ.toAlgHom} :=
    Quotient.lift (fun σ => ⟨_, σ, rfl⟩) fun σ τ h =>
      Subtype.ext ((same_copy H τ σ).mpr (QuotientGroup.leftRel_apply.mp h))
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨σ⟩ ⟨τ⟩ h
    exact QuotientGroup.eq.mpr ((same_copy H τ σ).mp (congrArg Subtype.val h))
  · rintro ⟨_, σ, rfl⟩
    exact ⟨σ, rfl⟩

/-- `fld.between.middle-symmetries.proof`. Let `L/K` be a finite Galois extension with the group `G`,
`H` a subgroup, `M = L^H` and `N` the normaliser of `H`. -/
theorem middle_symmetries :
    -- `N` consists of the `σ` with `σHσ⁻¹ = H`
    (∀ σ, σ ∈ normalizer (H : Set (L ≃ₐ[K] L)) ↔ H.map (MulAut.conj σ).toMonoidHom = H) ∧
    -- (a)
    (∃ Φ : ((L ≃ₐ[K] L) ⧸ H) → (fixedField H →ₐ[K] L),
      (∀ (σ : L ≃ₐ[K] L) (x : fixedField H), Φ σ x = σ x) ∧ Function.Bijective Φ) ∧
    -- (b)
    (∀ H' : Subgroup (L ≃ₐ[K] L), Nonempty (fixedField H ≃ₐ[K] fixedField H') ↔
      ∃ σ : L ≃ₐ[K] L, H' = H.map (MulAut.conj σ).toMonoidHom) ∧
    -- (c)
    ((∀ σ : L ≃ₐ[K] L, (fixedField H).map σ.toAlgHom = fixedField H ↔
        σ ∈ normalizer (H : Set (L ≃ₐ[K] L))) ∧
      ∃ e : (normalizer (H : Set (L ≃ₐ[K] L)) ⧸
          H.subgroupOf (normalizer (H : Set (L ≃ₐ[K] L)))) ≃* (fixedField H ≃ₐ[K] fixedField H),
        ∀ (σ : normalizer (H : Set (L ≃ₐ[K] L))) (x : fixedField H), (e σ x : L) = σ.1 x) ∧
    -- (d)
    Nat.card {F : IntermediateField K L // ∃ σ : L ≃ₐ[K] L, F = (fixedField H).map σ.toAlgHom} =
      (normalizer (H : Set (L ≃ₐ[K] L))).index ∧
    finrank K (fixedField H) = Nat.card (fixedField H ≃ₐ[K] fixedField H) *
      Nat.card {F : IntermediateField K L // ∃ σ : L ≃ₐ[K] L,
        F = (fixedField H).map σ.toAlgHom} := by
  let e := QuotientGroup.liftEquiv _ (restrict_surjective H) (restrict_ker H).symm
  refine ⟨fun σ => mem_normalizer_iff_map_conj_eq, ⟨ofCoset H, fun _ _ => rfl, ofCoset_bijective H⟩,
    isomorphic H, ⟨stable H, e, fun _ _ => rfl⟩, card_copies H, ?_⟩
  -- `[M : K] = [G : H] = [N : H][G : N]`
  rw [card_copies, ← Nat.card_congr e.toEquiv, ← index_eq_card,
    (Galois.Correspondence.correspondence.2.2.2.2 H).2.2]
  exact (relIndex_mul_index le_normalizer).symm

end Arche.Lessons.Next.N3Between.MiddleSymmetries
