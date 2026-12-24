import Arche.Lessons.Manifolds.LiftedFlows
import Arche.Lessons.Manifolds.SubmanifoldStructure

/-! The local form of a smooth map whose derivative is surjective, injective or bijective, and
the image of an embedding. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.SubmanifoldStructure
open Arche.Lessons.Manifolds.Frobenius (shift d_shift)
open Arche.Lessons.Manifolds.LiftedFlows (toPartial)
namespace Arche.Lessons.Manifolds.LocalForm

section Coordinates

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Step 1, the induction: the derivative of the inverse is the inverse of the derivative, so the
inverse has one continuous derivative more than was known. -/
theorem smooth_inverse (Φ : OpenPartialHomeomorph V F) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hb : ∀ x ∈ Φ.source, (fderiv ℝ Φ x).IsInvertible) :
    ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  have hD : ∀ y ∈ Φ.target, HasFDerivAt Φ.symm (fderiv ℝ Φ (Φ.symm y)).inverse y := by
    intro y hy
    have hx := Φ.map_target hy
    obtain ⟨A, hA⟩ := hb _ hx
    have h1 := ((hΦ.contDiffAt (Φ.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
    rw [← hA] at h1 ⊢
    rw [ContinuousLinearMap.inverse_equiv]
    exact Φ.hasFDerivAt_symm hy h1
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.2 Φ.continuousOn_symm
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Φ.open_target]
    refine ⟨fun y hy => (hD y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun y => (fderiv ℝ Φ (Φ.symm y)).inverse) (fun y hy => ?_)
      fun y hy => (hD y hy).fderiv
    have hx := Φ.map_target hy
    obtain ⟨A, hA⟩ := hb _ hx
    have h1 : ContDiffAt ℝ n (fderiv ℝ Φ) (Φ.symm y) :=
      (hΦ.contDiffAt (Φ.open_source.mem_nhds hx)).fderiv_right (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ n ContinuousLinearMap.inverse (fderiv ℝ Φ (Φ.symm y)) := by
      rw [← hA]; exact contDiffAt_map_inverse A
    exact (h2.comp_contDiffWithinAt y (h1.comp_contDiffWithinAt y (ih y hy)))

/-- Step 1 in coordinates: the local inverse is smooth. -/
theorem local_inverse {f : V → F} {U : Set V} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {a : V}
    (ha : a ∈ U) (hb : Bijective (fderiv ℝ f a)) :
    ∃ Θ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, F) V F ∞,
      a ∈ Θ.source ∧ Θ.source ⊆ U ∧ ∀ x, Θ x = f x := by
  let A : V ≃L[ℝ] F := (LinearEquiv.ofBijective (fderiv ℝ f a : V →ₗ[ℝ] F) hb).toContinuousLinearEquiv
  have hA : (A : V →L[ℝ] F) = fderiv ℝ f a := rfl
  have hfa := hf.contDiffAt (hU.mem_nhds ha)
  let S : Set V := U ∩ fderiv ℝ f ⁻¹' range ((↑) : (V ≃L[ℝ] F) → V →L[ℝ] F)
  have hS : IsOpen S := (hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
    ContinuousLinearEquiv.isOpen
  let Φ := hfa.toOpenPartialHomeomorph f (f' := A)
    (by rw [hA]; exact (hfa.differentiableAt (by simp)).hasFDerivAt) (by simp)
  have haΦ : a ∈ Φ.source := hfa.mem_toOpenPartialHomeomorph_source _ _
  let Ψ := Φ.restrOpen S hS
  have hs : Ψ.source = Φ.source ∩ S := rfl
  have h1 : ContDiffOn ℝ ∞ Ψ Ψ.source := hf.mono fun x hx => hx.2.1
  exact ⟨toPartial Ψ h1 (smooth_inverse Ψ h1 fun x hx => hx.2.2), ⟨haΦ, ha, A, hA⟩,
    fun x hx => hx.2.1, fun x => rfl⟩

/-- A surjective linear map has as many linearly independent columns as its target has dimensions;
the other coordinates complete it to a bijection. -/
theorem add_coordinates (A : V →L[ℝ] F) (hA : Surjective A) :
    ∃ C : V →L[ℝ] (Fin (Module.finrank ℝ V - Module.finrank ℝ F) → ℝ), Bijective (A.prod C) := by
  classical
  let b := Module.finBasis ℝ V
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ fun i => A (b i)
  have : Fintype κ := Fintype.ofInjective a ha
  have htop : Submodule.span ℝ (range fun i => A (b i)) = ⊤ := by
    have : (range fun i => A (b i)) = A '' range b := by rw [← range_comp]; rfl
    rw [this]
    exact (Submodule.span_image (A : V →ₗ[ℝ] F)).trans (by
      rw [b.span_eq, Submodule.map_top]; exact LinearMap.range_eq_top.2 hA)
  have hκ : Fintype.card κ = Module.finrank ℝ F := by
    rw [← finrank_span_eq_card hli, hspan, htop, finrank_top]
  have hc : Fintype.card {i // i ∉ range a} = Module.finrank ℝ V - Module.finrank ℝ F := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      ← hκ, ← Set.toFinset_card, Set.toFinset_range, Finset.card_image_of_injective _ ha,
      Finset.card_univ]
  let e := Fintype.equivFinOfCardEq hc
  let C : V →ₗ[ℝ] (Fin (Module.finrank ℝ V - Module.finrank ℝ F) → ℝ) :=
    LinearMap.pi fun i => b.coord (e.symm i)
  refine ⟨C.toContinuousLinearMap, ?_⟩
  have hinj : Injective (A.prod C.toContinuousLinearMap) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : A v = 0 := congrArg Prod.fst hv
    have h2 : ∀ i, i ∉ range a → b.repr v i = 0 := fun i hi => by
      have := congrFun (congrArg Prod.snd hv) (e ⟨i, hi⟩)
      simpa [C] using this
    have h3 : ∑ j, b.repr v (a j) • A (b (a j)) = 0 := by
      rw [← h1]
      conv_rhs => rw [← b.sum_repr v, map_sum]
      rw [← Finset.sum_image (s := Finset.univ) (g := a) (f := fun i => b.repr v i • A (b i))
        fun x _ y _ h => ha h]
      simp only [map_smul]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [h2 i (by simpa using hi), zero_smul]
    have h4 := Fintype.linearIndependent_iff.1 hli _ h3
    apply b.repr.injective
    ext i
    change b.repr v i = b.repr 0 i
    rw [map_zero]; change _ = (0 : ℝ)
    by_cases hi : i ∈ range a
    · obtain ⟨j, rfl⟩ := hi; exact h4 j
    · exact h2 i hi
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := (A : V →ₗ[ℝ] F)) hA
  have hdim : Module.finrank ℝ V =
      Module.finrank ℝ (F × (Fin (Module.finrank ℝ V - Module.finrank ℝ F) → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (A.prod C.toContinuousLinearMap).toLinearMap)).1 hinj⟩

/-- An injective linear map has as many linearly independent rows as its source has dimensions;
the unit vectors of the other rows complete it to a bijection. -/
theorem add_parameters {l : ℕ} (A : V →L[ℝ] F) (hl : l = Module.finrank ℝ F - Module.finrank ℝ V)
    (hA : Injective A) : ∃ C : (Fin l → ℝ) →L[ℝ] F, Bijective (A.coprod C) := by
  subst hl
  classical
  let b := Module.finBasis ℝ F
  let r : Fin (Module.finrank ℝ F) → Module.Dual ℝ V := fun i => b.coord i ∘ₗ (A : V →ₗ[ℝ] F)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ r
  have : Fintype κ := Fintype.ofInjective a ha
  have htop : Submodule.span ℝ (range r) = ⊤ := by
    have h1 : range r = (A : V →ₗ[ℝ] F).dualMap '' range b.dualBasis := by
      rw [← range_comp]; congr 1; funext i; ext v; simp [r]
    rw [h1, Submodule.span_image, b.dualBasis.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (LinearMap.dualMap_surjective_of_injective hA)
  have hκ : Fintype.card κ = Module.finrank ℝ V := by
    rw [← finrank_span_eq_card hli, hspan, htop, finrank_top, Subspace.dual_finrank_eq]
  have hc : Fintype.card {i // i ∉ range a} = Module.finrank ℝ F - Module.finrank ℝ V := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      ← hκ, ← Set.toFinset_card, Set.toFinset_range, Finset.card_image_of_injective _ ha,
      Finset.card_univ]
  let e := Fintype.equivFinOfCardEq hc
  let C : (Fin (Module.finrank ℝ F - Module.finrank ℝ V) → ℝ) →ₗ[ℝ] F :=
    Fintype.linearCombination ℝ fun i => b (e.symm i)
  have hC : ∀ z, C z = ∑ i, z i • b (e.symm i) := fun z => rfl
  refine ⟨C.toContinuousLinearMap, ?_⟩
  have hinj : Injective (A.coprod C.toContinuousLinearMap) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, z⟩ hv
    replace hv : A v + C z = 0 := hv
    -- the chosen rows do not see the added parameters
    have h1 : ∀ j, r (a j) v = 0 := fun j => by
      have h := congrArg (b.coord (a j)) hv
      have h' : b.coord (a j) (C z) = 0 := by
        rw [hC, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : (e.symm i : Fin _) ≠ a j := fun h => (e.symm i).2 ⟨j, h.symm⟩
        simp [this]
      rw [map_add, h', add_zero, map_zero] at h
      exact h
    have h2 : ∀ q ∈ Submodule.span ℝ (range r), q v = 0 := by
      rw [← hspan]
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq => obtain ⟨j, rfl⟩ := hq; exact h1 j
      | zero => rfl
      | add q q' _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
      | smul c q _ h => rw [LinearMap.smul_apply, h, smul_zero]
    have h3 : v = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun q =>
      h2 q (by rw [htop]; trivial)
    subst h3
    rw [map_zero, zero_add, hC] at hv
    have h4 := Fintype.linearIndependent_iff.1
      (b.linearIndependent.comp _ (Subtype.val_injective.comp e.symm.injective)) z hv
    exact Prod.ext rfl (funext h4)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := (A : V →ₗ[ℝ] F)) hA
  have hdim : Module.finrank ℝ (V × (Fin (Module.finrank ℝ F - Module.finrank ℝ V) → ℝ)) =
      Module.finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (A.coprod C.toContinuousLinearMap).toLinearMap)).1 hinj⟩

end Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {f : M → N}

lemma d_bijective (φ : Chart I M F) {p : M} (hp : p ∈ φ.source) : Bijective (d φ p) :=
  ⟨fun _ _ h => d_inj φ hp h, fun w => ⟨e φ (φ p) w, by
    have := d_e φ (mem_target φ hp) w
    rwa [left_inv φ hp] at this⟩⟩

lemma e_bijective (φ : Chart I M F) {p : M} (hp : p ∈ φ.source) : Bijective (e φ (φ p)) :=
  ⟨LeftInverse.injective (g := d φ p) fun w => by
    have := d_e φ (mem_target φ hp) w
    rwa [left_inv φ hp] at this, fun v => ⟨d φ p v, e_d φ hp v⟩⟩

/-- A chart around `p` that sends `p` to `0`. -/
def centred (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] (p : M) :
    Chart I M E := (chart I p).trans (shift (.refl ℝ E) (chart I p p))

lemma mem_centred (p : M) : p ∈ (centred I p).source := ⟨mem_chart p, trivial⟩

lemma centred_apply (p : M) : centred I p p = 0 := sub_self (chart I p p)

/-- The map `f` read in two charts, and its domain. -/
abbrev rd (φ : Chart I M F) (ψ : Chart J N F') (f : M → N) : F → F' := ψ ∘ f ∘ φ.symm

abbrev rdDom (φ : Chart I M F) (ψ : Chart J N F') (f : M → N) : Set F :=
  φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)

lemma rdDom_open (hf : ContMDiff I J ∞ f) (φ : Chart I M F) (ψ : Chart J N F') :
    IsOpen (rdDom φ ψ f) :=
  φ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage (ψ.open_source.preimage hf.continuous)

lemma rd_smooth (hf : ContMDiff I J ∞ f) (φ : Chart I M F) (ψ : Chart J N F') :
    ContDiffOn ℝ ∞ (rd φ ψ f) (rdDom φ ψ f) := fun u hu => by
  have h1 := (hf _).comp u (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hu.1))
  have h2 := ContMDiffAt.comp u (g := ψ)
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hu.2)) h1
  exact h2.contDiffAt.contDiffWithinAt

lemma rd_deriv (hf : ContMDiff I J ∞ f) (φ : Chart I M F) (ψ : Chart J N F') {p : M}
    (hp : p ∈ φ.source) (hψ : f p ∈ ψ.source) (v : F) :
    fderiv ℝ (rd φ ψ f) (φ p) v = d ψ (f p) (mfderiv I J f p (e φ (φ p) v)) := by
  have hl := left_inv φ hp
  have e1 := φ.symm.mdifferentiableAt (by simp) (mem_target φ hp)
  have e2 : MDifferentiableAt I J f (φ.symm (φ p)) := (hf _).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply (φ p) (g := f) e2 e1 v
  have h2 := mfderiv_comp_apply (φ p) (g := ψ) (f := f ∘ φ.symm) (by
    change MDifferentiableAt J 𝓘(ℝ, F') ψ (f (φ.symm (φ p)))
    rw [hl]; exact ψ.mdifferentiableAt (by simp) hψ) (e2.comp (φ p) e1) v
  rw [mfderiv_eq_fderiv] at h2
  refine h2.trans ?_
  change d ψ (f (φ.symm (φ p))) _ = _
  rw [hl] at h1 ⊢
  exact congrArg (d ψ (f p)) h1

/-- Step 1, which is (c). -/
theorem bijective_form (hf : ContMDiff I J ∞ f) {p : M} (hb : Bijective (mfderiv I J f p)) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, p ∈ Φ.source ∧ ∀ x ∈ Φ.source, Φ x = f x := by
  let φ := chart I p
  let ψ := chart J (f p)
  have hp : p ∈ φ.source := mem_chart p
  have hψ : f p ∈ ψ.source := mem_chart (f p)
  obtain ⟨Θ, h1, h2, h3⟩ := local_inverse (rdDom_open hf φ ψ) (rd_smooth hf φ ψ) (a := φ p)
    ⟨mem_target φ hp, by change f (φ.symm (φ p)) ∈ ψ.source; rwa [left_inv φ hp]⟩ (by
      rw [show ⇑(fderiv ℝ (rd φ ψ f) (φ p)) = d ψ (f p) ∘ mfderiv I J f p ∘ e φ (φ p) from
        funext (rd_deriv hf φ ψ hp hψ)]
      exact (d_bijective ψ hψ).comp (hb.comp (e_bijective φ hp)))
  have key : ∀ x ∈ φ.source, φ x ∈ Θ.source → f x ∈ ψ.source ∧ Θ (φ x) = ψ (f x) := by
    intro x hx hxΘ
    have h4 := (h2 hxΘ).2
    have h5 := h3 (φ x)
    simp only [mem_preimage, rd, comp_apply] at h4 h5
    rw [left_inv φ hx] at h4 h5
    exact ⟨h4, h5⟩
  refine ⟨(φ.trans Θ).trans ψ.symm, ⟨⟨hp, h1⟩, ?_⟩, ?_⟩
  · change Θ (φ p) ∈ ψ.target
    rw [(key p hp h1).2]; exact mem_target ψ hψ
  · rintro x ⟨⟨hx, hx'⟩, -⟩
    obtain ⟨h4, h5⟩ := key x hx hx'
    change ψ.symm (Θ (φ x)) = f x
    rw [h5, left_inv ψ h4]

/-- Step 2, which is (a): `f` is the projection to the first coordinates. The last coordinates are
some of those of a chart around `p`. -/
theorem surjective_form (hf : ContMDiff I J ∞ f) {p : M} (hs : Surjective (mfderiv I J f p))
    (ψ : Chart J N F) (hψ : f p ∈ ψ.source) (h0 : ψ (f p) = 0) :
    ∃ φ : Chart I M (F × (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)),
      p ∈ φ.source ∧ φ p = 0 ∧ MapsTo f φ.source ψ.source ∧
        ∀ x ∈ φ.source, ψ (f x) = (φ x).1 := by
  let φ₀ := centred I p
  have hp : p ∈ φ₀.source := mem_centred p
  have hp0 : φ₀ p = 0 := centred_apply p
  let g := rd φ₀ ψ f
  have hgp : g (φ₀ p) = 0 := by
    change ψ (f (φ₀.symm (φ₀ p))) = 0
    rw [left_inv φ₀ hp, h0]
  obtain ⟨C, hC⟩ := add_coordinates (fderiv ℝ g (φ₀ p)) (by
    rw [show ⇑(fderiv ℝ g (φ₀ p)) = d ψ (f p) ∘ mfderiv I J f p ∘ e φ₀ (φ₀ p) from
      funext (rd_deriv hf φ₀ ψ hp hψ)]
    exact (d_bijective ψ hψ).2.comp (hs.comp (e_bijective φ₀ hp).2))
  have hdom : φ₀ p ∈ rdDom φ₀ ψ f :=
    ⟨mem_target φ₀ hp, by change f (φ₀.symm (φ₀ p)) ∈ ψ.source; rwa [left_inv φ₀ hp]⟩
  have hg := rd_smooth hf φ₀ ψ
  have hd : HasFDerivAt (fun u => (g u, C u)) ((fderiv ℝ g (φ₀ p)).prod C) (φ₀ p) :=
    ((hg.contDiffAt ((rdDom_open hf φ₀ ψ).mem_nhds hdom)).differentiableAt
      (by simp)).hasFDerivAt.prodMk C.hasFDerivAt
  obtain ⟨Θ, h1, h2, h3⟩ := local_inverse (rdDom_open hf φ₀ ψ)
    (hg.prodMk C.contDiff.contDiffOn) hdom (by rw [hd.fderiv]; exact hC)
  refine ⟨φ₀.trans Θ, ⟨hp, h1⟩, ?_, ?_, ?_⟩
  · refine (h3 (φ₀ p)).trans ?_
    change (g (φ₀ p), C (φ₀ p)) = 0
    rw [hgp, hp0, map_zero]; rfl
  · rintro x ⟨hx, hx'⟩
    have h4 : f (φ₀.symm (φ₀ x)) ∈ ψ.source := (h2 hx').2
    rwa [left_inv φ₀ hx] at h4
  · rintro x ⟨hx, hx'⟩
    have h4 : (Θ (φ₀ x)).1 = ψ (f (φ₀.symm (φ₀ x))) := congrArg Prod.fst (h3 (φ₀ x))
    rw [left_inv φ₀ hx] at h4
    exact h4.symm

/-- Step 3, which is (b): `f` is the inclusion of the first coordinates. -/
theorem injective_form (hf : ContMDiff I J ∞ f) {p : M} (hi : Injective (mfderiv I J f p)) :
    ∃ (φ : Chart I M (Fin (Module.finrank ℝ E) → ℝ))
      (ψ : Chart J N (Coord (Module.finrank ℝ E) (Module.finrank ℝ E' - Module.finrank ℝ E))),
      p ∈ φ.source ∧ MapsTo f φ.source ψ.source ∧ ∀ x ∈ φ.source, ψ (f x) = (φ x, 0) := by
  let B : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := .ofFinrankEq (by rw [Module.finrank_fin_fun])
  let φ₀ : Chart I M (Fin (Module.finrank ℝ E) → ℝ) := (centred I p).trans (shift B 0)
  let ψ₀ := centred J (f p)
  have hp : p ∈ φ₀.source := ⟨mem_centred p, trivial⟩
  have hp0 : φ₀ p = 0 := by
    change B (centred I p p - 0) = 0
    rw [centred_apply, sub_zero, map_zero]
  have hψ : f p ∈ ψ₀.source := mem_centred (f p)
  let g := rd φ₀ ψ₀ f
  obtain ⟨C, hC⟩ := add_parameters (l := Module.finrank ℝ E' - Module.finrank ℝ E)
    (fderiv ℝ g (φ₀ p)) (by rw [Module.finrank_fin_fun]) (by
    rw [show ⇑(fderiv ℝ g (φ₀ p)) = d ψ₀ (f p) ∘ mfderiv I J f p ∘ e φ₀ (φ₀ p) from
      funext (rd_deriv hf φ₀ ψ₀ hp hψ)]
    exact (d_bijective ψ₀ hψ).1.comp (hi.comp (e_bijective φ₀ hp).1))
  have hdom : φ₀ p ∈ rdDom φ₀ ψ₀ f :=
    ⟨mem_target φ₀ hp, by change f (φ₀.symm (φ₀ p)) ∈ ψ₀.source; rwa [left_inv φ₀ hp]⟩
  have hg := rd_smooth hf φ₀ ψ₀
  have hO := rdDom_open hf φ₀ ψ₀
  let G : Coord (Module.finrank ℝ E) (Module.finrank ℝ E' - Module.finrank ℝ E) → E' :=
    fun z => g z.1 + C z.2
  have hG : ContDiffOn ℝ ∞ G (rdDom φ₀ ψ₀ f ×ˢ univ) :=
    (hg.comp (s := rdDom φ₀ ψ₀ f ×ˢ univ) contDiff_fst.contDiffOn fun _ hz => hz.1).add
      (C.contDiff.comp contDiff_snd).contDiffOn
  have hd : HasFDerivAt G ((fderiv ℝ g (φ₀ p)).coprod C) (φ₀ p, 0) := by
    have h1 := ((hg.contDiffAt (hO.mem_nhds hdom)).differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp (φ₀ p, (0 : Fin _ → ℝ)) (g := g) h1 hasFDerivAt_fst).add
      (C.hasFDerivAt.comp (φ₀ p, (0 : Fin _ → ℝ)) hasFDerivAt_snd)
  obtain ⟨Θ, h1, h2, h3⟩ := local_inverse (hO.prod isOpen_univ) hG
    (a := (φ₀ p, 0)) ⟨hdom, trivial⟩ (by rw [hd.fderiv]; exact hC)
  have hG0 : ∀ u, G (u, 0) = g u := fun u => by simp [G]
  -- the points whose coordinates lie in the domain of the inverse of `G`
  let S : Set (Fin (Module.finrank ℝ E) → ℝ) := {u | (u, 0) ∈ Θ.source}
  have hS : IsOpen S := Θ.open_source.preimage (by fun_prop)
  have key : ∀ x ∈ (restr φ₀ hS).source, f x ∈ ψ₀.source ∧ (φ₀ x, 0) ∈ Θ.source ∧
      Θ (φ₀ x, 0) = ψ₀ (f x) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := (restr_source φ₀ hS).1 hx
    have h4 : f (φ₀.symm (φ₀ x)) ∈ ψ₀.source := (h2 hx2).1.2
    have h5 : Θ (φ₀ x, 0) = ψ₀ (f (φ₀.symm (φ₀ x))) := (h3 _).trans (hG0 _)
    rw [left_inv φ₀ hx1] at h4 h5
    exact ⟨h4, hx2, h5⟩
  refine ⟨restr φ₀ hS, ψ₀.trans Θ.symm, (restr_source φ₀ hS).2 ⟨hp, h1⟩, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨h4, h5, h6⟩ := key x hx
    exact ⟨h4, by change ψ₀ (f x) ∈ Θ.target; rw [← h6]; exact Θ.map_source h5⟩
  · obtain ⟨h4, h5, h6⟩ := key x hx
    change Θ.symm (ψ₀ (f x)) = _
    rw [← h6]; exact Θ.left_inv h5

/-- Step 4: around each point of the image of an embedding there is an adapted chart in which `f`
is the identity. -/
theorem embedding_chart (hf : ContMDiff I J ∞ f) (hi : ∀ p, Injective (mfderiv I J f p))
    (he : Topology.IsEmbedding f) (p : M) :
    ∃ (φ : Chart I M (Fin (Module.finrank ℝ E) → ℝ))
      (ψ : Chart J N (Coord (Module.finrank ℝ E) (Module.finrank ℝ E' - Module.finrank ℝ E))),
      f p ∈ ψ.source ∧ Adapted ψ (range f) ∧
        ∀ x, f x ∈ ψ.source → x ∈ φ.source ∧ ψ (f x) = (φ x, 0) := by
  obtain ⟨φ, ψ, hp, hm, hφ⟩ := injective_form hf (hi p)
  obtain ⟨W', hW', hV⟩ := he.isInducing.isOpen_iff.1 φ.open_source
  have hWV : ∀ x, f x ∈ W' ↔ x ∈ φ.source := fun x => by rw [← hV]; rfl
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' W') :=
    ψ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage hW'
  have hpO : (φ p, (0 : Fin _ → ℝ)) ∈ ψ.target ∩ ψ.symm ⁻¹' W' := by
    rw [← hφ p hp]
    refine ⟨mem_target ψ (hm hp), ?_⟩
    change ψ.symm (ψ (f p)) ∈ W'
    rw [left_inv ψ (hm hp)]; exact (hWV p).2 hp
  obtain ⟨Q₁, Q', hQ₁, hQ', hpQ₁, h0, hQ⟩ := isOpen_prod_iff.1 hO _ _ hpO
  let Q := Q₁ ∩ φ.target
  have oQ : IsOpen (Q ×ˢ Q') := (hQ₁.inter φ.open_target).prod hQ'
  have hsrc : ∀ y, y ∈ (restr ψ oQ).source ↔ y ∈ ψ.source ∧ ψ y ∈ Q ×ˢ Q' := fun y =>
    restr_source ψ oQ
  have hin : ∀ x, f x ∈ (restr ψ oQ).source → x ∈ φ.source ∧ ψ (f x) = (φ x, 0) := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hsrc _).1 hx
    have h3 : ψ.symm (ψ (f x)) ∈ W' := (hQ ⟨h2.1.1, h2.2⟩).2
    rw [left_inv ψ h1] at h3
    exact ⟨(hWV x).1 h3, hφ x ((hWV x).1 h3)⟩
  refine ⟨φ, restr ψ oQ, (hsrc _).2 ⟨hm hp, ?_⟩, fun y hy => ⟨?_, fun h => ?_⟩, hin⟩
  · rw [hφ p hp]; exact ⟨⟨hpQ₁, mem_target φ hp⟩, h0⟩
  · rintro ⟨x, rfl⟩
    exact congrArg Prod.snd (hin x hy).2
  · obtain ⟨h1, h2⟩ := (hsrc _).1 hy
    have h3 : (ψ y).2 = 0 := h
    have h4 := mem_source φ h2.1.2
    refine ⟨φ.symm (ψ y).1, ψ.injOn (hm h4) h1 ?_⟩
    rw [hφ _ h4, right_inv φ h2.1.2, ← h3]

/-- (d) of `geo.manifolds.local-form`: the image of an embedding is a submanifold. -/
theorem embedding_image (hf : ContMDiff I J ∞ f) (hi : ∀ p, Injective (mfderiv I J f p))
    (he : Topology.IsEmbedding f) :
    IsSubmanifold J (Module.finrank ℝ E) (Module.finrank ℝ E' - Module.finrank ℝ E) (range f) := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨φ, ψ, h1, h2, -⟩ := embedding_chart hf hi he p
  exact ⟨ψ, h1, h2⟩

/-- (d), second part: `f` is a diffeomorphism onto its image. -/
theorem embedding_diffeo (hf : ContMDiff I J ∞ f) (hi : ∀ p, Injective (mfderiv I J f p))
    (he : Topology.IsEmbedding f) :
    letI := charted (embedding_image hf hi he)
    ∃ D : M ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ range f, ∀ x, (D x : N) = f x := by
  have hL := embedding_image hf hi he
  let _ := charted hL
  let q : M ≃ range f := Equiv.ofInjective f he.injective
  refine ⟨⟨q, lift_smooth hL (f := q) hf, ?_⟩, fun x => rfl⟩
  intro y
  obtain ⟨p, rfl⟩ := q.surjective y
  obtain ⟨φ, ψ, h1, -, h2⟩ := embedding_chart hf hi he p
  have e1 : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, Coord _ _) ∞
      (fun y : range f => ψ (y : N)) (q p) :=
    ContMDiffAt.comp (q p) (g := ψ) (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds h1))
      (inclusion_smooth hL (q p))
  have e2 : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (fun y : range f => (ψ (y : N)).1) (q p) :=
    ContMDiffAt.comp (q p) (g := Prod.fst) contDiff_fst.contDiffAt.contMDiffAt e1
  obtain ⟨h3, h4⟩ := h2 p h1
  have h5 : (ψ (q p : N)).1 = φ p := congrArg Prod.fst h4
  have e3 := ContMDiffAt.comp (q p) (g := φ.symm) (by
    rw [h5]; exact φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds (mem_target φ h3))) e2
  refine e3.congr_of_eventuallyEq ?_
  filter_upwards [(ψ.open_source.preimage continuous_subtypeVal).mem_nhds h1] with y hy
  obtain ⟨x, rfl⟩ := q.surjective y
  obtain ⟨h6, h7⟩ := h2 x hy
  change q.symm (q x) = φ.symm (ψ (f x)).1
  rw [h7, left_inv φ h6, Equiv.symm_apply_apply]

/-- `geo.manifolds.local-form.proof`. The four parts of the local form of a smooth map. -/
theorem localForm (hf : ContMDiff I J ∞ f) :
    (∀ p, Surjective (mfderiv I J f p) →
      ∀ ψ : Chart J N (Fin (Module.finrank ℝ E') → ℝ), f p ∈ ψ.source → ψ (f p) = 0 →
      Module.finrank ℝ E' ≤ Module.finrank ℝ E ∧
      ∃ φ : Chart I M (Coord (Module.finrank ℝ E') (Module.finrank ℝ E - Module.finrank ℝ E')),
        p ∈ φ.source ∧ φ p = 0 ∧ MapsTo f φ.source ψ.source ∧ ∀ x ∈ φ.source, ψ (f x) = (φ x).1) ∧
    (∀ p, Injective (mfderiv I J f p) → Module.finrank ℝ E ≤ Module.finrank ℝ E' ∧
      ∃ (φ : Chart I M (Fin (Module.finrank ℝ E) → ℝ))
        (ψ : Chart J N (Coord (Module.finrank ℝ E) (Module.finrank ℝ E' - Module.finrank ℝ E))),
        p ∈ φ.source ∧ MapsTo f φ.source ψ.source ∧ ∀ x ∈ φ.source, ψ (f x) = (φ x, 0)) ∧
    (∀ p, Bijective (mfderiv I J f p) →
      ∃ Φ : PartialDiffeomorph I J M N ∞, p ∈ Φ.source ∧ ∀ x ∈ Φ.source, Φ x = f x) ∧
    ((∀ p, Injective (mfderiv I J f p)) → Topology.IsEmbedding f →
      ∃ hL : IsSubmanifold J (Module.finrank ℝ E) (Module.finrank ℝ E' - Module.finrank ℝ E)
          (range f),
        letI := charted hL
        ∃ D : M ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ range f, ∀ x, (D x : N) = f x) := by
  refine ⟨fun p hs ψ hψ h0 => ⟨LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv I J f p : E →L[ℝ] E').toLinearMap) hs, ?_⟩,
    fun p hi => ⟨LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv I J f p : E →L[ℝ] E').toLinearMap) hi, injective_form hf hi⟩,
    fun p hb => bijective_form hf hb,
    fun hi he => ⟨embedding_image hf hi he, embedding_diffeo hf hi he⟩⟩
  have h := surjective_form hf hs ψ hψ h0
  rwa [Module.finrank_fin_fun] at h

end Arche.Lessons.Manifolds.LocalForm
