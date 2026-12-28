import Arche.Lessons.Morse.Generic
import Arche.Lessons.Manifolds.LocalForm
import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Function MeasureTheory
open scoped RealInnerProductSpace Manifold ContDiff Topology
open Arche.Lessons.Morse.Shared Arche.Lessons.Morse.Generic
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.LocalForm

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Morse

variable {m n : ℕ}

def height {M : Type*} (F : M → X n) (a : X n) (p : M) := ⟪a,F p⟫

def bad (W : Set (X m)) (F : X m → X n) : Set (X n) :=
  {a | ∃ x ∈ W, grad (height F a) x = 0 ∧ (hess (height F a) x).det = 0}

section Graph

variable {W : Set (X m)} {F : X m → X n} (ho : IsOpen W) (hf : ContDiffOn ℝ 2 F W)
include ho hf

lemma first (a : X n) (i : Fin m) {x : X m} (hx : x ∈ W) :
    part i (height F a) x = ⟪a, fderiv ℝ F x (unit i)⟫ :=
  DFunLike.congr_fun (((innerSL ℝ a).hasFDerivAt.comp x
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt).fderiv) _

lemma second (a : X n) (i j : Fin m) {x : X m} (hx : x ∈ W) :
    hess (height F a) x i j =
      ⟪a, fderiv ℝ (fun y => fderiv ℝ F y (unit j)) x (unit i)⟫ := by
  have eq : part j (height F a) =ᶠ[𝓝 x] fun y => ⟪a, fderiv ℝ F y (unit j)⟫ := by
    filter_upwards [ho.mem_nhds hx] with y hy using first ho hf a j hy
  have d : ContDiffAt ℝ 1 (fun y => fderiv ℝ F y (unit j)) x :=
    ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  change fderiv ℝ (part j (height F a)) x (unit i) = _
  rw [eq.fderiv_eq]
  exact DFunLike.congr_fun (((innerSL ℝ a).hasFDerivAt.comp x
    (d.differentiableAt one_ne_zero).hasFDerivAt).fderiv) _

/-- Step 3. On a compact set of witnesses the simultaneous equations are closed
and projecting away that compact factor preserves closedness. -/
lemma closed_bad {K : Set (X m)} (hk : IsCompact K) (sub : K ⊆ W) : IsClosed (bad K F) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let z : X n × K → X m := fun q => q.2.val
  have cz : Continuous z := continuous_subtypeVal.comp continuous_snd
  have mz : ∀ q, z q ∈ W := fun q => sub q.2.property
  have cg : Continuous (fun q : X n × K => grad (height F q.1) (z q)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp (continuous_pi fun i => ?_)
    change Continuous (fun q : X n × K => part i (height F q.1) (z q))
    simp_rw [first ho hf _ _ (mz _)]
    exact continuous_fst.inner (((hf.continuousOn_fderiv_of_isOpen ho (by norm_num)).comp_continuous
      cz mz).clm_apply continuous_const)
  have ch : Continuous (fun q : X n × K => hess (height F q.1) (z q)) := by
    refine continuous_matrix fun i j => ?_
    simp_rw [second ho hf _ _ _ (mz _)]
    have d : ContDiffOn ℝ 1 (fun y => fderiv ℝ F y (unit j)) W :=
      (hf.fderiv_of_isOpen ho (by norm_num)).clm_apply contDiffOn_const
    exact continuous_fst.inner (((d.continuousOn_fderiv_of_isOpen ho le_rfl).comp_continuous
      cz mz).clm_apply continuous_const)
  have h := isClosedMap_fst_of_compactSpace _
    ((isClosed_eq cg (continuous_const (y := 0))).inter
      (isClosed_eq ch.matrix_det (continuous_const (y := 0))))
  convert h using 1
  ext a
  exact ⟨fun ⟨x,hx,e⟩ => ⟨(a,⟨x,hx⟩),e,rfl⟩,fun ⟨⟨b,x⟩,e,he⟩ =>
    he ▸ (show b ∈ bad K F from ⟨_,x.2,e⟩)⟩

lemma fSigma : ∃ B : ℕ → Set (X n), (∀ k, IsClosed (B k)) ∧ bad W F = ⋃ k, B k := by
  have := ho.locallyCompactSpace
  obtain ⟨K,hK,e⟩ := (show IsSigmaCompact W from isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance)
  have sub : ∀ k, K k ⊆ W := fun k => e ▸ subset_iUnion K k
  have eq : bad W F = ⋃ k, bad (K k) F := by
    ext a
    constructor
    · rintro ⟨x,hx,h⟩
      rw [← e] at hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨k,x,hk,h⟩
    · intro ha
      obtain ⟨k,x,hk,h⟩ := mem_iUnion.mp ha
      exact ⟨x,sub k hk,h⟩
  exact ⟨_, fun k => closed_bad ho hf (hK k) (sub k), eq⟩


omit ho hf in
lemma local_jets {f g : X m → ℝ} {x : X m} (e : f =ᶠ[𝓝 x] g) :
    grad f x = grad g x ∧ hess f x = hess g x := by
  constructor
  · ext i
    exact DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) _
  · ext i j
    have d : part j f =ᶠ[𝓝 x] part j g := by
      filter_upwards [e.fderiv (𝕜 := ℝ)] with y hy using DFunLike.congr_fun hy _
    exact DFunLike.congr_fun (d.fderiv_eq (𝕜 := ℝ)) _

/-- Step 4. Vary only the coordinates selected by P. This holds for every
offset a, in particular those supported on the remaining coordinates. -/
lemma slices (P : X n →L[ℝ] X m) (graph : ∀ x ∈ W, P (F x) = x) (a : X n) :
    ∀ᵐ b : X m, a - (ContinuousLinearMap.adjoint P) b ∉ bad W F := by
  have sm : ContDiffOn ℝ 2 (height F a) W := contDiffOn_const.inner ℝ hf
  filter_upwards [generic m ho sm] with b hb
  rintro ⟨x,hx,hg,hd⟩
  have eq : height F (a - (ContinuousLinearMap.adjoint P) b) =ᶠ[𝓝 x] tilt (height F a) b := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [height,tilt,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,graph y hy]
  obtain ⟨g,h⟩ := local_jets eq
  rw [g] at hg
  rw [h] at hd
  have non := (hb x hx hg).1
  rw [Nondegenerate,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at non
  exact non hd

/-- Fubini applied to translated slices. Switching the order yields a null
translate of the exceptional set, hence a null exceptional set. -/
lemma graph_ae (P : X n →L[ℝ] X m) (graph : ∀ x ∈ W, P (F x) = x) :
    ∀ᵐ a : X n, a ∉ bad W F := by
  obtain ⟨B,hB,e⟩ := fSigma ho hf
  have meas : MeasurableSet (bad W F) := by
    rw [e]
    exact MeasurableSet.iUnion fun k => (hB k).measurableSet
  let L := ContinuousLinearMap.adjoint P
  have sw : ∀ᵐ b : X m, ∀ᵐ a : X n, a - L b ∉ bad W F := by
    refine (Measure.ae_ae_comm (p := fun (a : X n) (b : X m) => a - L b ∉ bad W F) ?_).mp
      (Eventually.of_forall (slices ho hf P graph))
    exact (show Continuous (fun q : X n × X m => q.1 - L q.2) by fun_prop).measurable meas.compl
  obtain ⟨b,hb⟩ := sw.exists
  simpa using (quasiMeasurePreserving_add_right volume (L b)).ae hb

end Graph


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

local notation "d₀" => Module.finrank ℝ E

/-- Step 1. Select the coordinates by extracting a basis from the rows. -/
lemma select (A : E →L[ℝ] X n) (ha : Injective A) :
    ∃ (j : Fin d₀ ↪ Fin n) (P : X n →L[ℝ] X d₀),
      (∀ z i, P z i = z (j i)) ∧ Bijective (P.comp A) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let rows := A.toLinearMap.dualMap ∘ b.dualBasis
  have full : Submodule.span ℝ (range rows) = ⊤ := by
    unfold rows
    rw [Set.range_comp, Submodule.span_image, b.dualBasis.span_eq,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective ha)
  obtain ⟨ι, a, inj, sp, li⟩ := exists_linearIndependent' ℝ rows
  rw [full] at sp
  let : Fintype ι := Fintype.ofInjective a inj
  have card : Fintype.card ι = d₀ := by
    rw [← finrank_span_eq_card li, sp, finrank_top, Subspace.dual_finrank_eq]
  let e := (Fintype.equivFinOfCardEq card).symm
  let j : Fin d₀ ↪ Fin n := ⟨a ∘ e, inj.comp e.injective⟩
  let P : X n →L[ℝ] X d₀ := (EuclideanSpace.equiv (Fin d₀) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (j i))
  have hi : Injective (P.comp A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have le : Submodule.span ℝ (range (rows ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℝ E v) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective k
      change b.dualBasis (j i) (A v) = 0
      have h : A v (j i) = 0 := congrArg (fun z : X d₀ => z i) hv
      simpa [b] using h
    rw [sp] at le
    exact (Module.forall_dual_apply_eq_zero_iff ℝ v).mp fun q => le (Submodule.mem_top)
  exact ⟨j,P,fun _ _ => rfl, hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (P.comp A).toLinearMap)
      (by simp)).mp hi⟩


variable [IsManifold I ∞ M] [I.Boundaryless]

lemma graph_chart {F : M → X n} (hf : ContMDiff I 𝓘(ℝ, X n) ∞ F)
    (hi : ∀ p, Injective (mfderiv I 𝓘(ℝ, X n) F p)) (p : M) :
    ∃ (φ : Chart I M (X d₀)) (j : Fin d₀ ↪ Fin n) (P : X n →L[ℝ] X d₀),
      p ∈ φ.source ∧ (∀ z i, P z i = z (j i)) ∧ ∀ x ∈ φ.target, P (F (φ.symm x)) = x := by
  let A : E →L[ℝ] X n := mfderiv I 𝓘(ℝ,X n) F p
  obtain ⟨j,P,hj,hb⟩ := select A (hi p)
  have sm : ContMDiff I 𝓘(ℝ,X d₀) ∞ (P ∘ F) := P.contDiff.contMDiff.comp hf
  have eq := mfderiv_comp p (g := P)
    (P.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    ((hf p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,P.fderiv] at eq
  obtain ⟨φ,hp,he⟩ := bijective_form sm (p := p) (by rw [eq]; exact hb)
  refine ⟨φ,j,P,hp,hj,fun x hx => ?_⟩
  exact (he _ (φ.map_target hx)).symm.trans (φ.right_inv hx)

lemma parametrized {F : M → X n} (hf : ContMDiff I 𝓘(ℝ, X n) ∞ F)
    (φ : Chart I M (X m)) : ContDiffOn ℝ 2 (F ∘ φ.symm) φ.target := by
  intro x hx
  have h := (hf _).comp x (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hx))
  rw [contMDiffAt_iff_contDiffAt] at h
  exact (h.of_le (by simp)).contDiffWithinAt

def critical (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Set M :=
  {p | mfderiv I 𝓘(ℝ,ℝ) f p = 0}

lemma grad_zero {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (φ : Chart I M (X m)) {p : M} (hp : p ∈ φ.source) (hc : p ∈ critical I f) :
    grad (f ∘ φ.symm) (φ p) = 0 := by
  have eq := mfderiv_comp (φ p) ((hf _).mdifferentiableAt (by simp))
    (φ.symm.mdifferentiableAt (by simp) (φ.map_source hp))
  have hz : mfderiv I 𝓘(ℝ,ℝ) f (φ.symm (φ p)) = 0 := by rw [left_inv φ hp]; exact hc
  rw [mfderiv_eq_fderiv, hz, ContinuousLinearMap.zero_comp] at eq
  ext i
  exact DFunLike.congr_fun eq (unit i)

/-- The chart can be chosen around every point, including regular points. -/
def goodCharts (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop :=
  ∀ p : M, ∃ φ : Chart I M (X d₀), p ∈ φ.source ∧ ContDiffOn ℝ 2 (f ∘ φ.symm) φ.target ∧
    (grad (f ∘ φ.symm) (φ p) = 0 → Nondegenerate (f ∘ φ.symm) (φ p))

def allGood (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop :=
  ∀ p ∈ critical I f, ∃ φ : Chart I M (X d₀), p ∈ φ.source ∧ Nondegenerate (f ∘ φ.symm) (φ p)

lemma sufficient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (h : goodCharts I f) :
    allGood I f := by
  intro p hp
  obtain ⟨φ,hp',_,non⟩ := h p
  exact ⟨φ,hp',non (grad_zero hf φ hp' hp)⟩


/-- Steps 1–4, part (a). The inclusion is allowed to be any smooth immersion. -/
theorem heights [LindelofSpace M] {F : M → X n} (hf : ContMDiff I 𝓘(ℝ,X n) ∞ F)
    (hi : ∀ p, Injective (mfderiv I 𝓘(ℝ,X n) F p)) :
    ∀ᵐ a : X n, ContMDiff I 𝓘(ℝ,ℝ) ∞ (height F a) ∧ allGood I (height F a) ∧
      goodCharts I (height F a) := by
  choose φ j P hp _hcoord hj using graph_chart hf hi
  obtain ⟨t,ct,cover⟩ := countable_cover_nhds (U := fun p => (φ p).source)
    (fun p => (φ p).open_source.mem_nhds (hp p))
  have := ct.to_subtype
  have ae : ∀ᵐ a : X n, ∀ q : t, a ∉ bad (φ q).target (F ∘ (φ q).symm) :=
    ae_all_iff.mpr fun q =>
      graph_ae (φ q).open_target (parametrized hf (φ q)) (P q) (hj q)
  filter_upwards [ae] with a ha
  have sm : ContMDiff I 𝓘(ℝ,ℝ) ∞ (height F a) := (innerSL ℝ a).contDiff.contMDiff.comp hf
  suffices h : goodCharts I (height F a) from ⟨sm,sufficient sm h,h⟩
  intro p
  obtain ⟨q,hq,pq⟩ := mem_iUnion₂.mp (cover.symm.subset (mem_univ p))
  refine ⟨φ q,pq,contDiffOn_const.inner ℝ (parametrized hf (φ q)),fun hz => ?_⟩
  rw [Nondegenerate,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact fun det => ha ⟨q,hq⟩ ⟨_,(φ q).map_source pq,hz,det⟩

/-- Step 5. At a critical point use the local inverse of the gradient. At a
regular point use its continuity to exclude all nearby critical points. -/
lemma closed_discrete {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (h : goodCharts I f) :
    IsClosed (critical I f) ∧ IsDiscrete (critical I f) := by
  rw [isClosed_and_discrete_iff]
  intro p
  obtain ⟨φ,hp,sm,non⟩ := h p
  have hx := φ.map_source hp
  have ev : ∀ᶠ y in 𝓝 (φ p), grad (f ∘ φ.symm) y = 0 → y = φ p := by
    by_cases hz : grad (f ∘ φ.symm) (φ p) = 0
    · obtain ⟨B,hB,mem,_,unique⟩ := isolated φ.open_target sm hx hz (non hz)
      filter_upwards [hB.mem_nhds mem] with y hy using unique y hy
    · have c := (gradOne φ.open_target sm).continuousOn.continuousAt (φ.open_target.mem_nhds hx)
      filter_upwards [c.eventually_ne hz] with y hy he using (hy he).elim
  have c := φ.contMDiffOn.continuousOn.continuousAt (φ.open_source.mem_nhds hp)
  rw [disjoint_principal_right]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp),
    (c.eventually ev).filter_mono nhdsWithin_le_nhds] with q hne hq eu
  intro hc
  have eq := eu (grad_zero hf φ hq hc)
  exact hne ((φ.left_inv hq).symm.trans ((congrArg φ.symm eq).trans (φ.left_inv hp)))

/-- Step 5, part (b), via Whitney embedding. -/
theorem compact (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧ (critical I f).Finite ∧ allGood I f := by
  obtain ⟨n,F,hF,_,hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨a,sm,h,h'⟩ := (heights hF hi).exists
  obtain ⟨hc,hd⟩ := closed_discrete sm h'
  exact ⟨_,sm,hc.isCompact.finite hd,h⟩


open Arche.Lessons.Manifolds.Submanifolds Arche.Lessons.Manifolds.SubmanifoldStructure

/-- Part (a) in the submanifold structure furnished by geo.manifolds.manifold.
The derivative of the inclusion is injective because the first coordinates
of the adapted ambient chart compose with it to give the chart on L. -/
theorem submanifold {k l : ℕ} {L : Set (X n)} (hL : IsSubmanifold 𝓘(ℝ,X n) k l L) :
    letI := charted hL
    ∀ᵐ a : X n, allGood 𝓘(ℝ,Fin k → ℝ) (fun p : L => ⟪a,(p : X n)⟫) := by
  let _ := charted hL
  let _ := isManifold hL
  let J := 𝓘(ℝ,Fin k → ℝ)
  let F : L → X n := Subtype.val
  have sm : ContMDiff J 𝓘(ℝ,X n) ∞ F := inclusion_smooth hL
  have inj : ∀ p : L, Injective (mfderiv J 𝓘(ℝ,X n) F p) := by
    intro p v w e
    let ψ := adapted hL p
    have dr : MDifferentiableAt 𝓘(ℝ,X n) J (Prod.fst ∘ ψ) (F p) :=
      (contDiff_fst.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)).comp _
        (ψ.mdifferentiableAt (by simp) (adapted_mem hL p))
    have chain := mfderiv_comp p dr ((sm p).mdifferentiableAt (by simp))
    apply d_inj (chart J p) (mem_chart p)
    change mfderiv J J ((Prod.fst ∘ ψ) ∘ F) p v = mfderiv J J ((Prod.fst ∘ ψ) ∘ F) p w
    rw [chain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e]
  exact (heights sm inj).mono fun _ h => h.2.1


/-- top.drawings.morse.proof, both parts. -/
theorem certificate (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] :
    (∀ {n k l : ℕ} {L : Set (X n)} (hL : IsSubmanifold 𝓘(ℝ,X n) k l L),
      letI := charted hL
      ∀ᵐ a : X n, allGood 𝓘(ℝ,Fin k → ℝ) (fun p : L => ⟪a,(p : X n)⟫)) ∧
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧ (critical I f).Finite ∧ allGood I f :=
  ⟨fun hL => submanifold hL, compact I M⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Morse
