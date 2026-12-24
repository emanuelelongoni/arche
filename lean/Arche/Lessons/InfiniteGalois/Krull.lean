import Mathlib.FieldTheory.KrullTopology
import Arche.Lessons.InfiniteGalois.Layers
import Arche.Lessons.Galois.Correspondence
namespace Arche.Lessons.InfiniteGalois.Krull
open IntermediateField Polynomial Topology Pointwise Module
open Arche.Lessons.InfiniteGalois
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The coset `σ Gal(L/E)` consists of the automorphisms that agree with `σ` on `E`. -/
theorem mem_coset (E : IntermediateField K L) (σ τ : L ≃ₐ[K] L) :
    τ ∈ σ • (E.fixingSubgroup : Set (L ≃ₐ[K] L)) ↔ ∀ x ∈ E, τ x = σ x := by
  rw [mem_leftCoset_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  exact forall₂_congr fun x _ => σ.symm_apply_eq

/-- The Krull topology of Mathlib is the one of fld.infinite-galois.group. -/
theorem isOpen_iff (U : Set (L ≃ₐ[K] L)) : IsOpen U ↔ ∀ σ ∈ U, ∃ E : IntermediateField K L,
    FiniteDimensional K E ∧ σ • (E.fixingSubgroup : Set (L ≃ₐ[K] L)) ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun σ _ => ?_
  have basis := GroupFilterBasis.nhds_hasBasis (galGroupBasis K L) σ
  refine (basis.mem_iff (t := U)).trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨E, fin, rfl⟩, rfl⟩, h⟩
    exact ⟨E, fin, h⟩
  · rintro ⟨E, fin, h⟩
    exact ⟨_, ⟨_, ⟨E, fin, rfl⟩, rfl⟩, h⟩

theorem coset_open (E : IntermediateField K L) [FiniteDimensional K E] (σ : L ≃ₐ[K] L) :
    IsOpen (σ • (E.fixingSubgroup : Set (L ≃ₐ[K] L))) :=
  (isOpen_iff _).mpr fun τ hτ => ⟨E, ‹_›, fun ρ hρ => (mem_coset E σ ρ).mpr fun x hx =>
    ((mem_coset E τ ρ).mp hρ x hx).trans ((mem_coset E σ τ).mp hτ x hx)⟩

/-- Every field of finite degree lies in one that is finite and Galois. -/
theorem enlarge [IsGalois K L] (M : IntermediateField K L) [FiniteDimensional K M] :
    ∃ E : IntermediateField K L, M ≤ E ∧ FiniteDimensional K E ∧ IsGalois K E := by
  obtain ⟨S, rfl⟩ := IntermediateField.essFiniteType_iff.mp
    (inferInstance : Algebra.EssFiniteType K M)
  obtain ⟨E, h, r⟩ := Layers.finiteLayer (K := K) (S : Set L) S.finite_toSet
  exact ⟨E, adjoin_le_iff.mpr h, r⟩

/-- Step 1, the basis at `σ` given by the finite Galois layers. -/
theorem mem_nhds [IsGalois K L] (σ : L ≃ₐ[K] L) (s : Set (L ≃ₐ[K] L)) :
    s ∈ 𝓝 σ ↔ ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      σ • (E.fixingSubgroup : Set (L ≃ₐ[K] L)) ⊆ s := by
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨U, hs, hU, hσ⟩
    obtain ⟨M, _, h⟩ := (isOpen_iff U).mp hU σ hσ
    obtain ⟨E, le, fin, gal⟩ := enlarge M
    exact ⟨E, fin, gal, fun τ hτ => hs (h ((mem_coset M σ τ).mpr fun x hx =>
      (mem_coset E σ τ).mp hτ x (le hx)))⟩
  · rintro ⟨E, _, _, h⟩
    exact ⟨_, h, coset_open E σ, (mem_coset E σ σ).mpr fun _ _ => rfl⟩

/-- Step 1. `(σU)(τU) = στU` and `(σU)⁻¹ = σ⁻¹U` for the normal subgroups `U = Gal(L/E)`. -/
theorem topologicalGroup [IsGalois K L] : IsTopologicalGroup (L ≃ₐ[K] L) where
  continuous_mul := continuous_iff_continuousAt.mpr fun ⟨σ, τ⟩ s hs => by
    obtain ⟨E, fin, gal, h⟩ := (mem_nhds _ s).mp hs
    refine Filter.mem_map.mpr (Filter.mem_of_superset (prod_mem_nhds
      ((mem_nhds σ _).mpr ⟨E, fin, gal, subset_rfl⟩)
      ((mem_nhds τ _).mpr ⟨E, fin, gal, subset_rfl⟩)) ?_)
    rintro ⟨σ', τ'⟩ ⟨h₁, h₂⟩
    refine h ((mem_coset E _ _).mpr fun x hx => ?_)
    change σ' (τ' x) = σ (τ x)
    rw [(mem_coset E τ τ').mp h₂ x hx]
    exact (mem_coset E σ σ').mp h₁ _ (Layers.stable E τ.toAlgHom hx)
  continuous_inv := continuous_iff_continuousAt.mpr fun σ s hs => by
    obtain ⟨E, fin, gal, h⟩ := (mem_nhds _ s).mp hs
    refine Filter.mem_map.mpr (Filter.mem_of_superset
      ((mem_nhds σ _).mpr ⟨E, fin, gal, subset_rfl⟩) ?_)
    refine fun σ' h' => h ((mem_coset E _ _).mpr fun x hx => ?_)
    apply σ'.injective
    change σ' (σ'.symm x) = σ' (σ.symm x)
    exact (σ'.apply_symm_apply x).trans ((σ.apply_symm_apply x).symm.trans
      ((mem_coset E σ σ').mp h' _ (Layers.stable E σ.symm.toAlgHom hx)).symm)

/-- Step 1. Automorphisms that differ at `α` have disjoint cosets of `Gal(L/K(α))`. -/
theorem hausdorff [IsGalois K L] : T2Space (L ≃ₐ[K] L) := by
  refine ⟨fun σ τ ne => ?_⟩
  obtain ⟨α, hα⟩ := DFunLike.exists_ne ne
  have := adjoin.finiteDimensional (IsGalois.integral K α)
  have mem := mem_adjoin_simple_self K α
  refine ⟨_, _, coset_open K⟮α⟯ σ, coset_open K⟮α⟯ τ, (mem_coset _ σ σ).mpr fun _ _ => rfl,
    (mem_coset _ τ τ).mpr fun _ _ => rfl, Set.disjoint_left.mpr fun ρ h₁ h₂ => hα ?_⟩
  exact ((mem_coset _ σ ρ).mp h₁ α mem).symm.trans ((mem_coset _ τ ρ).mp h₂ α mem)

/-- Step 2, a conjugate `β ≠ α` over `M` gives an automorphism over `M` that moves `α`. -/
theorem moves [IsGalois K L] (M : IntermediateField K L) {α : L} (hα : α ∉ M) :
    ∃ σ ∈ M.fixingSubgroup, σ α ≠ α := by
  have int : IsIntegral M α := IsGalois.integral M α
  let g := minpoly M α
  have two : 1 < (g.rootSet L).ncard := by
    have h : Fintype.card (g.rootSet L) = g.natDegree :=
      card_rootSet_eq_natDegree (IsGalois.separable M α) (IsGalois.splits M α)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, h]
    refine lt_of_le_of_ne (Nat.succ_le_of_lt (minpoly.natDegree_pos int)) fun e => hα ?_
    obtain ⟨m, rfl⟩ := minpoly.natDegree_eq_one_iff.mp e.symm
    exact m.2
  obtain ⟨β, hβ, ne⟩ := Set.exists_ne_of_one_lt_ncard two α
  let φ : M⟮α⟯ →ₐ[M] L := (algHomAdjoinIntegralEquiv M int).symm
    ⟨β, mem_aroots.mpr ⟨minpoly.ne_zero int, (mem_rootSet.mp hβ).2⟩⟩
  obtain ⟨σ, h⟩ := Layers.restriction M⟮α⟯ φ
  refine ⟨σ.restrictScalars K, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    fun x hx => σ.commutes ⟨x, hx⟩, ?_⟩
  change σ α ≠ α
  rw [show σ α = β from (h (AdjoinSimple.gen M α)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen M int _)]
  exact ne

/-- Step 2. The fixed field of `Gal(L/M)` is `M`. -/
theorem fixed [IsGalois K L] (M : IntermediateField K L) : fixedField M.fixingSubgroup = M := by
  apply le_antisymm
  · intro α h
    by_contra hα
    obtain ⟨σ, hσ, ne⟩ := moves M hα
    exact ne ((mem_fixedField_iff _ α).mp h σ hσ)
  · exact fun x hx => (mem_fixedField_iff _ x).mpr fun σ hσ =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x hx

/-- Step 3. `Gal(L/M)` is closed. -/
theorem closed [IsGalois K L] (M : IntermediateField K L) :
    IsClosed (M.fixingSubgroup : Set (L ≃ₐ[K] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro σ hσ
  rw [Set.mem_compl_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
  push Not at hσ
  obtain ⟨α, hα, ne⟩ := hσ
  refine ⟨K⟮α⟯, adjoin.finiteDimensional (IsGalois.integral K α), fun τ hτ mem => ne ?_⟩
  rw [← (mem_coset _ σ τ).mp hτ α (mem_adjoin_simple_self K α)]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp mem α hα

/-- Step 4, on a finite Galois layer `E` an automorphism over `L^H` agrees with an element of
`H`, by the finite correspondence for the group of restrictions. -/
theorem agree (H : Subgroup (L ≃ₐ[K] L)) (E : IntermediateField K L) [FiniteDimensional K E]
    [IsGalois K E] {σ : L ≃ₐ[K] L} (hσ : σ ∈ (fixedField H).fixingSubgroup) :
    ∃ τ ∈ H, ∀ x ∈ E, τ x = σ x := by
  let HE : Subgroup (E ≃ₐ[K] E) := H.map (Layers.res E)
  have mem : Layers.res E σ ∈ (fixedField HE).fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => Subtype.ext ?_
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x
      ((mem_fixedField_iff _ _).mpr fun τ hτ => ?_)
    exact congrArg Subtype.val ((mem_fixedField_iff HE x).mp hx _ ⟨τ, hτ, rfl⟩)
  rw [Galois.Correspondence.correspondence.1 HE] at mem
  obtain ⟨τ, hτ, e⟩ := mem
  exact ⟨τ, hτ, fun x hx => congrArg Subtype.val (DFunLike.congr_fun e (⟨x, hx⟩ : E))⟩

/-- Step 4. The closure of `H` is `Gal(L/L^H)`. -/
theorem closure_eq [IsGalois K L] (H : Subgroup (L ≃ₐ[K] L)) :
    closure (H : Set (L ≃ₐ[K] L)) = (fixedField H).fixingSubgroup := by
  apply subset_antisymm
  · exact closure_minimal (fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      fun x hx => (mem_fixedField_iff H x).mp hx σ hσ) (closed _)
  · intro σ hσ
    refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨E, _, _, h⟩ := (mem_nhds σ s).mp hs
    obtain ⟨τ, hτ, e⟩ := agree H E hσ
    exact ⟨τ, h ((mem_coset E σ τ).mpr e), hτ⟩

/-- The two maps are inverse to each other on closed subgroups. -/
theorem fixing_fixed [IsGalois K L] (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsClosed (H : Set (L ≃ₐ[K] L))) : (fixedField H).fixingSubgroup = H :=
  SetLike.coe_injective ((closure_eq H).symm.trans hH.closure_eq)

/-- Step 5, a field of finite degree has an open subgroup. -/
theorem open_of_finite (M : IntermediateField K L) [FiniteDimensional K M] :
    IsOpen (M.fixingSubgroup : Set (L ≃ₐ[K] L)) := by
  simpa using coset_open M 1

/-- Step 5, the index is counted on a finite Galois layer `E ⊇ M`. -/
theorem index [IsGalois K L] (M : IntermediateField K L) [FiniteDimensional K M] :
    M.fixingSubgroup.index = finrank K M := by
  obtain ⟨E, le, _, _⟩ := enlarge M
  let N : IntermediateField K E := M.restrict le
  have pre : M.fixingSubgroup = N.fixingSubgroup.comap (Layers.res E) := by
    ext σ
    rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => Subtype.ext (h x ((mem_restrict le x).mp hx)), fun h x hx =>
      congrArg Subtype.val (h (⟨x, le hx⟩ : E) ((mem_restrict le _).mpr hx))⟩
  obtain ⟨-, back, -, -, num⟩ := Galois.Correspondence.correspondence (K := K) (L := E)
  rw [pre, Subgroup.index_comap_of_surjective _ (Layers.res_surjective E),
    ← (num N.fixingSubgroup).2.2, back N]
  exact (restrictAlgEquiv le).toLinearEquiv.finrank_eq.symm

/-- Step 5, an open subgroup contains some `Gal(L/E)`, so `M ⊆ E`. -/
theorem finite_of_open [IsGalois K L] (M : IntermediateField K L)
    (h : IsOpen (M.fixingSubgroup : Set (L ≃ₐ[K] L))) : FiniteDimensional K M := by
  obtain ⟨E, _, hE⟩ := (isOpen_iff _).mp h 1 (one_mem M.fixingSubgroup)
  rw [one_smul] at hE
  have le : M ≤ E := by
    rw [← fixed M, ← fixed E]
    exact fun x hx => (mem_fixedField_iff _ x).mpr fun σ hσ =>
      (mem_fixedField_iff _ x).mp hx σ (hE hσ)
  exact FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion_injective le)

/-- Step 6. `σ Gal(L/M) σ⁻¹ = Gal(L/σ(M))`. -/
theorem conj (M : IntermediateField K L) (σ τ : L ≃ₐ[K] L) :
    σ⁻¹ * τ * σ ∈ M.fixingSubgroup ↔ τ ∈ (M.map σ.toAlgHom).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact (σ.symm_apply_eq).mp (h x hx)
  · exact fun h x hx => (σ.symm_apply_eq).mpr (h _ ⟨x, hx, rfl⟩)

/-- Step 6. Normal subgroups belong to the fields that every `σ` maps onto themselves. -/
theorem normal_iff_stable [IsGalois K L] (M : IntermediateField K L) :
    M.fixingSubgroup.Normal ↔ ∀ σ : L ≃ₐ[K] L, M.map σ.toAlgHom = M := by
  constructor
  · intro h σ
    rw [← fixed (M.map σ.toAlgHom), ← fixed M]
    congr 1
    rw [fixed M]
    ext τ
    rw [← conj]
    have := h.mem_comm_iff (a := σ⁻¹ * τ) (b := σ)
    rw [this, mul_inv_cancel_left]
  · refine fun h => ⟨fun τ hτ σ => ?_⟩
    have := (conj M σ⁻¹ τ).mpr (by rwa [h])
    rwa [inv_inv] at this

/-- Step 6. If every `σ` maps `M` onto itself, then `M/K` is Galois. -/
theorem galois_of_stable [IsGalois K L] (M : IntermediateField K L)
    (h : ∀ σ : L ≃ₐ[K] L, M.map σ.toAlgHom = M) : IsGalois K M := by
  rw [Layers.definition]
  intro α
  have int : IsIntegral K (α : L) := IsGalois.integral K _
  have eq : minpoly K (α : L) = minpoly K α := minpoly.algebraMap_eq (algebraMap M L).injective α
  refine ⟨(isIntegral_algebraMap_iff (B := L).mp int).isAlgebraic,
    eq ▸ IsGalois.separable K (α : L), ?_⟩
  have comp : ((minpoly K α).map (algebraMap K M)).map (algebraMap M L) =
      (minpoly K (α : L)).map (algebraMap K L) := by
    rw [Polynomial.map_map, eq, ← IsScalarTower.algebraMap_eq]
  refine Splits.of_splits_map (algebraMap M L) (comp ▸ IsGalois.splits K (α : L)) fun β hβ => ?_
  rw [comp] at hβ
  -- the homomorphism `K(α) → L` with `α ↦ β` extends to some `σ`
  obtain ⟨σ, hσ⟩ := Layers.restriction K⟮(α : L)⟯
    ((algHomAdjoinIntegralEquiv K int).symm ⟨β, hβ⟩)
  have e : σ α = β := (hσ (AdjoinSimple.gen K (α : L))).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen K int _)
  have mem : σ α ∈ M := (h σ).le ⟨α, α.2, rfl⟩
  exact ⟨⟨β, e ▸ mem⟩, rfl⟩

/-- fld.infinite-galois.krull.proof, all five parts and the bijection. -/
theorem krull [IsGalois K L] :
    -- (a)
    (IsTopologicalGroup (L ≃ₐ[K] L) ∧ T2Space (L ≃ₐ[K] L)) ∧
    -- (b)
    (∀ M : IntermediateField K L, IsClosed (M.fixingSubgroup : Set (L ≃ₐ[K] L)) ∧
      fixedField M.fixingSubgroup = M) ∧
    -- (c)
    (∀ H : Subgroup (L ≃ₐ[K] L),
      closure (H : Set (L ≃ₐ[K] L)) = (fixedField H).fixingSubgroup) ∧
    -- the inverse bijections
    (∃ e : IntermediateField K L ≃ {H : Subgroup (L ≃ₐ[K] L) // IsClosed (H : Set (L ≃ₐ[K] L))},
      (∀ M, (e M).1 = M.fixingSubgroup) ∧ (∀ H, e.symm H = fixedField H.1) ∧
      ∀ M N, M ≤ N ↔ (e N).1 ≤ (e M).1) ∧
    -- (d)
    (∀ M : IntermediateField K L,
      (FiniteDimensional K M ↔ IsOpen (M.fixingSubgroup : Set (L ≃ₐ[K] L))) ∧
      (FiniteDimensional K M → M.fixingSubgroup.index = finrank K M)) ∧
    -- (e)
    (∀ M : IntermediateField K L, (IsGalois K M ↔ M.fixingSubgroup.Normal) ∧
      ∀ _ : M.fixingSubgroup.Normal, ∃ e : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup ≃* (M ≃ₐ[K] M),
        ∀ (σ : L ≃ₐ[K] L) x, (e (QuotientGroup.mk σ) x : L) = σ x) := by
  refine ⟨⟨topologicalGroup, hausdorff⟩, fun M => ⟨closed M, fixed M⟩, closure_eq,
    ⟨⟨fun M => ⟨M.fixingSubgroup, closed M⟩, fun H => fixedField H.1, fixed,
      fun H => Subtype.ext (fixing_fixed H.1 H.2)⟩, fun _ => rfl, fun _ => rfl, fun M N =>
      ⟨fun h σ hσ => ?_, fun h => ?_⟩⟩,
    fun M => ⟨⟨fun _ => open_of_finite M, finite_of_open M⟩, fun _ => index M⟩,
    fun M => ⟨⟨fun _ => (normal_iff_stable M).mpr (Layers.image M),
      fun h => galois_of_stable M ((normal_iff_stable M).mp h)⟩, fun h => ?_⟩⟩
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (h hx)
  · rw [← fixed M, ← fixed N]
    exact fun x hx => (mem_fixedField_iff _ x).mpr fun σ hσ =>
      (mem_fixedField_iff _ x).mp hx σ (h hσ)
  · have := galois_of_stable M ((normal_iff_stable M).mp h)
    exact ⟨(QuotientGroup.quotientMulEquivOfEq (Layers.res_ker M).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (Layers.res_surjective M)), fun _ _ => rfl⟩

end Arche.Lessons.InfiniteGalois.Krull
