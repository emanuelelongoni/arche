import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.Tactic
namespace Arche.Lessons.InfiniteGalois.Layers
open IntermediateField Polynomial

/-- An extension of any degree is Galois, as in fld.infinite-galois.group, when every element is
algebraic and separable and its minimal polynomial splits. This is Mathlib's `IsGalois`. -/
theorem definition {K L : Type*} [Field K] [Field L] [Algebra K L] :
    IsGalois K L ↔ ∀ x : L, IsAlgebraic K x ∧ (minpoly K x).Separable ∧
      ((minpoly K x).map (algebraMap K L)).Splits :=
  ⟨fun _ x => ⟨(IsGalois.integral K x).isAlgebraic, IsGalois.separable K x, IsGalois.splits K x⟩,
    fun h => by
      have : Algebra.IsSeparable K L := ⟨fun x => (h x).2.1⟩
      have : Normal K L := normal_iff.mpr fun x => ⟨(h x).1.isIntegral, (h x).2.2⟩
      exact IsGalois.mk⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Step 1. Adjoin all roots of the product of the different minimal polynomials. -/
theorem finiteLayer [IsGalois K L] (S : Set L) (hS : S.Finite) :
    ∃ E : IntermediateField K L, S ⊆ E ∧ FiniteDimensional K E ∧ IsGalois K E := by
  classical
  let P : Finset K[X] := hS.toFinset.image (minpoly K)
  have hP {f : K[X]} (hf : f ∈ P) : ∃ x ∈ S, minpoly K x = f := by simpa [P] using hf
  let f : K[X] := ∏ g ∈ P, g
  have nz : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg => by
    obtain ⟨x, _, rfl⟩ := hP hg
    exact minpoly.ne_zero (IsGalois.integral K x)
  -- two different minimal polynomials have no common root
  have sep : f.Separable := by
    apply separable_prod'
    · intro g hg h hh ne
      obtain ⟨x, _, rfl⟩ := hP hg
      obtain ⟨y, _, rfl⟩ := hP hh
      have ix := minpoly.irreducible (IsGalois.integral K x)
      have iy := minpoly.irreducible (IsGalois.integral K y)
      refine (ix.coprime_iff_not_dvd).mpr fun d => ne ?_
      exact eq_of_monic_of_associated (minpoly.monic (IsGalois.integral K x))
        (minpoly.monic (IsGalois.integral K y)) (ix.associated_of_dvd iy d)
    · intro g hg
      obtain ⟨x, _, rfl⟩ := hP hg
      exact IsGalois.separable K x
  have spl : (f.map (algebraMap K L)).Splits := by
    rw [Polynomial.map_prod]
    apply Splits.prod
    intro g hg
    obtain ⟨x, _, rfl⟩ := hP hg
    exact IsGalois.splits K x
  let E := adjoin K (f.rootSet L)
  have sf : f.IsSplittingField K E := adjoin_rootSet_isSplittingField spl
  refine ⟨E, fun x hx => subset_adjoin _ _ ((mem_rootSet_of_ne nz).mpr ?_),
    IsSplittingField.finiteDimensional E f, IsGalois.of_separable_splitting_field sep⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hx)) (minpoly.aeval K x)

/-- Step 2, the extension by one element: `τ` extends to `M(α)` since the image of the minimal
polynomial `g` of `α` over `M` divides `f`, which splits. The target is written as a second field
`Ω`, so that `M` can act on it through `τ`. -/
theorem oneMore {Ω : Type*} [Field Ω] [Algebra K Ω] (M : IntermediateField K L) (τ : M →ₐ[K] Ω)
    (α : L) (int : IsIntegral K α) (hs : ((minpoly K α).map (algebraMap K Ω)).Splits) :
    ∃ (N : IntermediateField K L) (h : M ≤ N) (τ' : N →ₐ[K] Ω), α ∈ N ∧
      ∀ x : M, τ' (inclusion h x) = τ x := by
  let f := minpoly K α
  let g := minpoly M α
  have div : g ∣ f.map (algebraMap K M) := minpoly.dvd_map_of_isScalarTower K M α
  have div' : g.map (τ : M →+* Ω) ∣ f.map (algebraMap K Ω) := by
    have h := Polynomial.map_dvd (τ : M →+* Ω) div
    rwa [Polynomial.map_map, show (τ : M →+* Ω).comp (algebraMap K M) = algebraMap K Ω from
      τ.comp_algebraMap] at h
  have spl : (g.map (τ : M →+* Ω)).Splits := hs.of_dvd
    ((Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).mpr (minpoly.ne_zero int)) div'
  have deg : (g.map (τ : M →+* Ω)).degree ≠ 0 := by
    rw [degree_map]
    exact (minpoly.degree_pos int.tower_top).ne'
  obtain ⟨β, hβ⟩ := spl.exists_eval_eq_zero deg
  -- send `α` to `β`
  let _ : Algebra M Ω := (τ : M →+* Ω).toAlgebra
  let φ : M⟮α⟯ →ₐ[M] Ω := (algHomAdjoinIntegralEquiv M int.tower_top).symm
    ⟨β, (mem_aroots.mpr ⟨minpoly.ne_zero int.tower_top, by rwa [aeval_def, ← eval_map]⟩)⟩
  refine ⟨M⟮α⟯.restrictScalars K, fun z hz => IntermediateField.algebraMap_mem M⟮α⟯ ⟨z, hz⟩,
    { φ.toRingHom with commutes' := fun k => ?_ }, mem_adjoin_simple_self M α, fun x => φ.commutes x⟩
  exact (φ.commutes (algebraMap K M k)).trans (τ.commutes k)

/-- Step 2. A maximal extension of `τ` is defined on `L`. -/
theorem extend [Normal K L] (M : IntermediateField K L) (τ : M →ₐ[K] L) :
    ∃ σ : L →ₐ[K] L, ∀ x : M, σ x = τ x := by
  -- pairs ordered by extension; the union of a chain is again a pair
  obtain ⟨m, hm, max⟩ := zorn_le_nonempty_Ici₀ (⟨M, τ⟩ : Lifts K L L)
    (fun c _ hc y hy => ⟨Lifts.union c hc, fun z hz => Lifts.le_union c hc hz⟩) _ le_rfl
  have all (α : L) : α ∈ m.carrier := by
    obtain ⟨N, h, τ', hα, ext⟩ := oneMore m.carrier m.emb α (Normal.isIntegral ‹_› α)
      (Normal.splits ‹_› α)
    exact (max (b := ⟨N, τ'⟩) ⟨h, ext⟩).1 hα
  let j : L →ₐ[K] m.carrier := (AlgHom.id K L).codRestrict m.carrier.toSubalgebra all
  exact ⟨m.emb.comp j, fun x => hm.2 x⟩

/-- Step 3. An endomorphism over `K` permutes the finite set of roots of each `f`. -/
theorem bijective [Algebra.IsAlgebraic K L] (σ : L →ₐ[K] L) : Function.Bijective σ := by
  refine ⟨σ.toRingHom.injective, fun α => ?_⟩
  let f := minpoly K α
  have nz : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have maps : Set.MapsTo σ (f.rootSet L) (f.rootSet L) := fun x hx => by
    rw [mem_rootSet_of_ne nz] at hx ⊢
    rw [aeval_algHom_apply, hx, map_zero]
  have : Finite (f.rootSet L) := f.rootSet_finite L
  obtain ⟨β, h⟩ := Finite.injective_iff_surjective.mp
    (maps.restrict_inj.mpr σ.toRingHom.injective.injOn)
    ⟨α, (mem_rootSet_of_ne nz).mpr (minpoly.aeval K α)⟩
  exact ⟨β, congrArg Subtype.val h⟩

/-- Part (b), from steps 2 and 3. -/
theorem restriction [Normal K L] (M : IntermediateField K L) (τ : M →ₐ[K] L) :
    ∃ σ : L ≃ₐ[K] L, ∀ x : M, σ x = τ x := by
  obtain ⟨σ, h⟩ := extend M τ
  exact ⟨AlgEquiv.ofBijective σ (bijective σ), h⟩

/-- Step 4, `σ(M) ⊆ M`: the roots of the minimal polynomial of `α ∈ M` are in `M`. -/
theorem stable (M : IntermediateField K L) [Normal K M] (σ : L →ₐ[K] L) {α : L} (hα : α ∈ M) :
    σ α ∈ M := by
  let a : M := ⟨α, hα⟩
  have int : IsIntegral K a := Normal.isIntegral ‹_› a
  have root : aeval (σ α) (minpoly K a) = 0 := by
    rw [aeval_algHom_apply, show α = M.val a from rfl, aeval_algHom_apply, minpoly.aeval,
      map_zero, map_zero]
  obtain ⟨b, h⟩ := (Normal.splits ‹_› a).mem_range_of_isRoot (i := algebraMap M L)
    ((Polynomial.map_ne_zero_iff (algebraMap K M).injective).mpr (minpoly.ne_zero int))
    (x := σ α) (by
      rw [IsRoot.def, eval_map, eval₂_map, ← IsScalarTower.algebraMap_eq]
      exact root)
  rw [← h]
  exact b.2

/-- Step 4, `σ(M) = M`. -/
theorem image (M : IntermediateField K L) [Normal K M] (σ : L ≃ₐ[K] L) :
    M.map σ.toAlgHom = M := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact stable M σ.toAlgHom hx
  · exact fun x hx => ⟨σ.symm x, stable M σ.symm.toAlgHom hx, σ.apply_symm_apply x⟩

/-- Step 4, the restriction to a Galois subextension. -/
def res (M : IntermediateField K L) [Normal K M] : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) where
  toFun σ := AlgEquiv.ofAlgHom
    ((σ.toAlgHom.comp M.val).codRestrict M.toSubalgebra fun x => stable M σ.toAlgHom x.2)
    ((σ.symm.toAlgHom.comp M.val).codRestrict M.toSubalgebra fun x => stable M σ.symm.toAlgHom x.2)
    (AlgHom.ext fun x => Subtype.ext (σ.apply_symm_apply x))
    (AlgHom.ext fun x => Subtype.ext (σ.symm_apply_apply x))
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem res_apply (M : IntermediateField K L) [Normal K M] (σ : L ≃ₐ[K] L) (x : M) :
    (res M σ x : L) = σ x := rfl

theorem res_surjective [Normal K L] (M : IntermediateField K L) [Normal K M] :
    Function.Surjective (res (K := K) (L := L) M) := by
  intro τ
  obtain ⟨σ, h⟩ := restriction M (M.val.comp τ.toAlgHom)
  exact ⟨σ, AlgEquiv.ext fun x => Subtype.ext (h x)⟩

theorem res_ker (M : IntermediateField K L) [Normal K M] :
    (res (K := K) (L := L) M).ker = M.fixingSubgroup := by
  ext σ
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : M)),
    fun h => AlgEquiv.ext fun x => Subtype.ext (h x x.2)⟩

/-- fld.infinite-galois.layers.proof, the three parts. -/
theorem layers [IsGalois K L] :
    (∀ S : Set L, S.Finite →
      ∃ E : IntermediateField K L, S ⊆ E ∧ FiniteDimensional K E ∧ IsGalois K E) ∧
    (∀ (M : IntermediateField K L) (τ : M →ₐ[K] L), ∃ σ : L ≃ₐ[K] L, ∀ x : M, σ x = τ x) ∧
    (∀ M : IntermediateField K L, IsGalois K M →
      (∀ σ : L ≃ₐ[K] L, M.map σ.toAlgHom = M) ∧
      ∃ r : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M), (∀ σ x, (r σ x : L) = σ x) ∧
        Function.Surjective r ∧ r.ker = M.fixingSubgroup) :=
  ⟨finiteLayer, restriction, fun M _ =>
    ⟨image M, res M, res_apply M, res_surjective M, res_ker M⟩⟩

end Arche.Lessons.InfiniteGalois.Layers
