import Arche.Lessons.Manifolds.SardEuclidean
import Arche.Lessons.Manifolds.ChartFields

/-! Sard's theorem for smooth maps between manifolds (`geo.manifolds.sard`), step 1: countably many
charts reduce it to Euclidean spaces, where `SardEuclidean` proves it by induction. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Manifold
open Arche.Lessons.Manifolds.FlatPoints Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.Manifolds.SardEuclidean
namespace Arche.Lessons.Manifolds.Sard

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The model space of a manifold in coordinates: `ℝ^n` with the dimension `n`. -/
abbrev Rn (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := Fin (Module.finrank ℝ F) → ℝ

/-- A subset of `N` has measure zero if for each chart `ψ` the image of its part in the domain of
`ψ` has measure zero in `ℝ^n`. -/
def MeasureZero (J : ModelWithCorners ℝ F H') (A : Set N) : Prop :=
  ∀ ψ : Chart J N (Rn F), volume (ψ '' (A ∩ ψ.source)) = 0

/-- The critical points of `f : M → N`. -/
def Critical (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H') (f : M → N) : Set M :=
  {x | ¬ Surjective (mfderiv I J f x)}

/-- `y` is a regular value of `f`. -/
def RegularValue (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H') (f : M → N) (y : N) :
    Prop := ∀ x, f x = y → Surjective (mfderiv I J f x)

/-- The linear coordinates of the model space. -/
def lin (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    F ≃L[ℝ] Rn F := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])

/-- Around each point there is a chart with values in `ℝ^n`. -/
lemma exists_chart (J : ModelWithCorners ℝ F H') [IsManifold J ∞ N] [J.Boundaryless] (y : N) :
    ∃ ψ : Chart J N (Rn F), y ∈ ψ.source :=
  ⟨(chart J y).trans (lin F).toDiffeomorph.toPartialDiffeomorph, mem_chart y, trivial⟩

/-- A set of measure zero in one chart has measure zero in every other chart. -/
lemma change_chart {A : Set N} {ψ : Chart J N (Rn F)} (hA : A ⊆ ψ.source)
    (h : volume (ψ '' A) = 0) : MeasureZero J A := by
  intro ψ'
  have h1 : ψ' '' (A ∩ ψ'.source) = (ψ' ∘ ψ.symm) '' (ψ '' (A ∩ ψ'.source)) := by
    rw [image_image]
    refine image_congr fun x hx => ?_
    change ψ' x = ψ' (ψ.symm (ψ x))
    rw [left_inv ψ (hA hx.1)]
  rw [h1]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_
    (measure_mono_null (image_mono inter_subset_left) h)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ψ.symm (ψ x) = x := left_inv ψ (hA hx.1)
  have h2 := ContMDiffAt.comp (ψ x) (g := ψ') (f := ψ.symm)
    (by rw [hx']; exact ψ'.contMDiffOn.contMDiffAt (ψ'.open_source.mem_nhds hx.2))
    (ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds (mem_target ψ (hA hx.1))))
  exact (h2.contDiffAt.differentiableAt (by simp)).differentiableWithinAt

/-- Step 1. In two charts the critical values are those of a map between open sets of Euclidean
spaces. -/
lemma local_null {f : M → N} (hf : ContMDiff I J ∞ f) (φ : Chart I M (Rn E))
    (ψ : Chart J N (Rn F)) :
    volume (ψ '' (f '' {x ∈ φ.source | f x ∈ ψ.source ∧ x ∈ Critical I J f})) = 0 := by
  let G : Rn E → Rn F := fun u => ψ (f (φ.symm u))
  let U : Set (Rn E) := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)
  have hU : IsOpen U := φ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage
    (ψ.open_source.preimage hf.continuous)
  have hsymm : ∀ u ∈ U, ContMDiffAt 𝓘(ℝ, Rn E) I ∞ φ.symm u := fun u hu =>
    φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hu.1)
  have hψ : ∀ y ∈ ψ.source, ContMDiffAt J 𝓘(ℝ, Rn F) ∞ ψ y := fun y hy =>
    ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hy)
  have hG : ContDiffOn ℝ ∞ G U := fun u hu =>
    (ContMDiffAt.comp u (g := ψ) (f := f ∘ φ.symm) (hψ _ hu.2)
      ((hf _).comp u (hsymm u hu))).contDiffAt.contDiffWithinAt
  refine measure_mono_null ?_ (euclidean _ _ U G hU hG)
  rintro _ ⟨_, ⟨x, ⟨hx, hfx, hc⟩, rfl⟩, rfl⟩
  have hb : φ.symm (φ x) = x := left_inv φ hx
  have hu : φ x ∈ U := ⟨mem_target φ hx, by
    change f (φ.symm (φ x)) ∈ ψ.source; rwa [hb]⟩
  have hc' : ¬ Surjective (mfderiv I J f (φ.symm (φ x))) := by rw [hb]; exact hc
  refine ⟨φ x, ⟨hu, fun hs => hc' fun w => ?_⟩, by change ψ (f (φ.symm (φ x))) = _; rw [hb]⟩
  -- the derivative of `G` is the derivative of `f` between two invertible maps
  have hchain : ∀ v, fderiv ℝ G (φ x) v =
      d ψ (f (φ.symm (φ x))) (mfderiv I J f (φ.symm (φ x)) (e φ (φ x) v)) := by
    intro v
    have h1 := mfderiv_comp_apply (φ x) (g := ψ) (f := f ∘ φ.symm)
      ((hψ _ hu.2).mdifferentiableAt (by simp))
      (((hf _).comp _ (hsymm _ hu)).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply (φ x) (g := f) (f := φ.symm)
      ((hf _).mdifferentiableAt (by simp)) ((hsymm _ hu).mdifferentiableAt (by simp)) v
    rw [h2, mfderiv_eq_fderiv] at h1
    exact h1
  obtain ⟨v, hv⟩ := hs (d ψ (f (φ.symm (φ x))) w)
  rw [hchain] at hv
  exact ⟨e φ (φ x) v, d_inj ψ hu.2 hv⟩

variable [IsManifold I ∞ M] [I.Boundaryless] [SecondCountableTopology M]
  [IsManifold J ∞ N] [J.Boundaryless]

/-- The critical values of a smooth map form a set of measure zero. -/
theorem critical_values {f : M → N} (hf : ContMDiff I J ∞ f) :
    MeasureZero J (f '' Critical I J f) := by
  intro ψ'
  have h0 : ψ' '' (f '' Critical I J f ∩ ψ'.source) =
      (ψ' ∘ f) '' (Critical I J f ∩ f ⁻¹' ψ'.source) := by
    rw [image_comp, image_inter_preimage]
  rw [h0]
  -- countably many charts are enough
  apply null_image_of_local
  rintro p -
  obtain ⟨φ, hφ⟩ := exists_chart I p
  obtain ⟨ψ, hψ⟩ := exists_chart J (f p)
  refine ⟨φ.source ∩ f ⁻¹' ψ.source, inter_mem (φ.open_source.mem_nhds hφ)
    ((ψ.open_source.preimage hf.continuous).mem_nhds hψ), ?_⟩
  have h1 := change_chart (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.1) (local_null hf φ ψ) ψ'
  refine measure_mono_null ?_ h1
  rintro _ ⟨x, ⟨⟨hc, hx'⟩, hx, hxψ⟩, rfl⟩
  exact ⟨f x, ⟨⟨x, ⟨hx, hxψ, hc⟩, rfl⟩, hx'⟩, rfl⟩

omit [IsManifold I ∞ M] [I.Boundaryless] [SecondCountableTopology M] in
/-- A nonempty open set does not have measure zero. -/
lemma not_null_of_open {V : Set N} (hV : IsOpen V) (hne : V.Nonempty) : ¬ MeasureZero J V := by
  intro h
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ψ, hψ⟩ := exists_chart J y
  have h1 : IsOpen (ψ '' (V ∩ ψ.source)) := by
    rw [inter_comm]; exact ψ.toOpenPartialHomeomorph.isOpen_image_source_inter hV
  exact h1.measure_ne_zero volume ⟨ψ y, y, ⟨hy, hψ⟩, rfl⟩ (h ψ)

/-- `geo.manifolds.sard.proof`. The critical values of a smooth map `f : M → N` form a set of
measure zero, the regular values are dense, and if `dim M < dim N`, the image has measure zero. -/
theorem sard {f : M → N} (hf : ContMDiff I J ∞ f) :
    MeasureZero J (f '' Critical I J f) ∧ Dense {y | RegularValue I J f y} ∧
      (Module.finrank ℝ E < Module.finrank ℝ F → MeasureZero J (range f)) := by
  have h := critical_values hf
  refine ⟨h, ?_, fun hdim => ?_⟩
  · rw [dense_iff_inter_open]
    intro V hV hne
    by_contra hcon
    refine not_null_of_open (J := J) hV hne fun ψ => measure_mono_null (image_mono ?_) (h ψ)
    refine inter_subset_inter_left _ fun y hy => ?_
    by_contra hy'
    exact hcon ⟨y, hy, fun x hx => by_contra fun hc => hy' ⟨x, hc, hx⟩⟩
  · -- no derivative is surjective
    have : Critical I J f = univ := eq_univ_of_forall fun x hs =>
      absurd (LinearMap.finrank_le_finrank_of_surjective
        (f := (mfderiv I J f x : E →L[ℝ] F).toLinearMap) hs) (not_le.2 hdim)
    rwa [this, image_univ] at h

end Arche.Lessons.Manifolds.Sard
