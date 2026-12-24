import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Arche.Lessons.VectorBundles.Shared

/-! The total space of a family of vector spaces over a manifold `M` of dimension `m`, such as the
tangent spaces or their duals. Each chart `φ` of `M` gives linear coordinates on the fibres over its
domain, and the changes of coordinates are smooth. Then the total space is a manifold of dimension
`2m` in exactly one way. This is Step 2 of `geo.manifolds.tangent-bundle.proof`, for both cases. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.VectorBundles.Shared (Pt Frame)
namespace Arche.Lessons.ManifoldForms.Total

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E m) M]

/-- The charts of `M`. -/
abbrev Ch (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E m) M] :=
  {φ : OpenPartialHomeomorph M (E m) // φ ∈ maximalAtlas 𝓘(ℝ, E m) ∞ M}

/-- Linear coordinates on the fibres for each chart, with smooth changes. -/
structure Coords (m : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (E m) M] (Fib : M → Type*)
    [∀ p, AddCommGroup (Fib p)] [∀ p, Module ℝ (Fib p)] where
  L : ∀ (φ : Ch m M) (p : M), p ∈ φ.1.source → Fib p ≃ₗ[ℝ] E m
  change : ∀ φ ψ : Ch m M, ∃ C : E m → E m →L[ℝ] E m,
    ContDiffOn ℝ ∞ C (φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) ∧
    ∀ p (hp : p ∈ φ.1.source) (hq : p ∈ ψ.1.source) (v : E m),
      L ψ p hq ((L φ p hp).symm v) = C (φ.1 p) v

variable {Fib : M → Type*} [∀ p, AddCommGroup (Fib p)] [∀ p, Module ℝ (Fib p)]

namespace Coords
variable (c : Coords m Fib)

open Classical in
/-- The map `Tφ`, defined on `π⁻¹(W)`. -/
def chart (φ : Ch m M) : PartialEquiv (Pt Fib) (E m × E m) where
  toFun e := (φ.1 e.base, if h : e.base ∈ φ.1.source then c.L φ _ h e.vec else 0)
  invFun y := ⟨φ.1.symm y.1, if h : y.1 ∈ φ.1.target then (c.L φ _ (φ.1.map_target h)).symm y.2 else 0⟩
  source := Pt.base ⁻¹' φ.1.source
  target := φ.1.target ×ˢ univ
  map_source' e he := ⟨φ.1.map_source he, trivial⟩
  map_target' y hy := φ.1.map_target hy.1
  left_inv' := by
    rintro ⟨p, v⟩ (hp : p ∈ φ.1.source)
    have key : ∀ q (hq : q ∈ φ.1.source), q = p → (⟨q, (c.L φ q hq).symm (c.L φ p hp v)⟩ : Pt Fib) = ⟨p, v⟩ := by
      rintro q hq rfl; rw [LinearEquiv.symm_apply_apply]
    simp only [dite_eq_left hp, dite_eq_left (φ.1.map_source hp)]
    exact key _ _ (φ.1.left_inv hp)
  right_inv' := by
    rintro ⟨x, v⟩ ⟨hx : x ∈ φ.1.target, -⟩
    simp only [dite_eq_left hx, dite_eq_left (φ.1.map_target hx), LinearEquiv.apply_symm_apply, φ.1.right_inv hx]

open Classical in
lemma chart_apply (φ : Ch m M) {p : M} (hp : p ∈ φ.1.source) (v : Fib p) :
    c.chart φ ⟨p, v⟩ = (φ.1 p, c.L φ p hp v) := by
  change (φ.1 p, dite _ _ _) = _; rw [dite_eq_left hp]

lemma chart_symm {φ : Ch m M} {p : M} (hp : p ∈ φ.1.source) (v : E m) :
    (c.chart φ).symm (φ.1 p, v) = ⟨p, (c.L φ p hp).symm v⟩ := by
  have h := (c.chart φ).left_inv (x := ⟨p, (c.L φ p hp).symm v⟩) hp
  rwa [chart_apply c φ hp, LinearEquiv.apply_symm_apply] at h

/-- The change of charts is smooth. -/
lemma change_smooth (φ ψ : Ch m M) : ContDiffOn ℝ ∞ (c.chart ψ ∘ (c.chart φ).symm)
    ((φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) ×ˢ univ) := by
  obtain ⟨C, hC, e⟩ := c.change φ ψ
  have h1 : ContDiffOn ℝ ∞ (ψ.1 ∘ φ.1.symm) (φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas ψ.2).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas φ.2).mono inter_subset_left) fun x hx => hx.2
  have h2 : ContDiffOn ℝ ∞ (fun y : E m × E m => ((ψ.1 ∘ φ.1.symm) y.1, C y.1 y.2))
      ((φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) ×ˢ univ) :=
    (h1.comp contDiffOn_fst fun y hy => (mem_prod.1 hy).1).prodMk
      ((hC.comp contDiffOn_fst fun y hy => (mem_prod.1 hy).1).clm_apply contDiffOn_snd)
  refine h2.congr ?_
  rintro ⟨x, v⟩ ⟨⟨hx, hx'⟩, -⟩
  have hp := φ.1.map_target hx
  have h3 := chart_symm c hp v
  rw [φ.1.right_inv hx] at h3
  rw [comp_apply, h3, chart_apply c ψ hx', e _ hp hx', φ.1.right_inv hx]
  rfl

lemma base_symm (φ : Ch m M) (y : E m × E m) : ((c.chart φ).symm y).base = φ.1.symm y.1 := rfl

/-- `O` is open if `Tφ(O ∩ π⁻¹(W))` is open for all charts `φ`. -/
@[reducible] def top : TopologicalSpace (Pt Fib) where
  IsOpen O := ∀ φ, IsOpen ((c.chart φ).target ∩ (c.chart φ).symm ⁻¹' O)
  isOpen_univ φ := by rw [preimage_univ, inter_univ]; exact φ.1.open_target.prod isOpen_univ
  isOpen_inter s t hs ht φ := by
    rw [preimage_inter, inter_inter_distrib_left]; exact (hs φ).inter (ht φ)
  isOpen_sUnion S hS φ := by
    rw [preimage_sUnion, inter_iUnion₂]; exact isOpen_biUnion fun s hs => hS s hs φ

lemma isOpen_iff {O : Set (Pt Fib)} : IsOpen[c.top] O ↔
    ∀ φ, IsOpen (c.chart φ '' (O ∩ Pt.base ⁻¹' φ.1.source)) := by
  refine forall_congr' fun φ => ?_
  have : c.chart φ '' (O ∩ Pt.base ⁻¹' φ.1.source) = (c.chart φ).target ∩ (c.chart φ).symm ⁻¹' O := by
    rw [inter_comm]; exact (c.chart φ).image_source_inter_eq' O
  rw [this]

/-- `Tφ` is a homeomorphism from an open set to an open set. -/
def homeo (φ : Ch m M) : @OpenPartialHomeomorph (Pt Fib) (E m × E m) c.top _ :=
  letI := c.top
  { c.chart φ with
    open_source := fun ψ => by
      have : (c.chart ψ).target ∩ (c.chart ψ).symm ⁻¹' (Pt.base ⁻¹' φ.1.source) =
          (ψ.1.target ∩ ψ.1.symm ⁻¹' φ.1.source) ×ˢ univ := by
        ext y; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, trivial⟩, fun h => ⟨⟨h.1.1, trivial⟩, h.1.2⟩⟩
      change IsOpen ((c.chart ψ).target ∩ (c.chart ψ).symm ⁻¹' (Pt.base ⁻¹' φ.1.source))
      rw [this]
      exact (ψ.1.isOpen_inter_preimage_symm φ.1.open_source).prod isOpen_univ
    open_target := φ.1.open_target.prod isOpen_univ
    continuousOn_toFun := by
      refine continuousOn_iff'.2 fun V hV => ⟨Pt.base ⁻¹' φ.1.source ∩ c.chart φ ⁻¹' V, fun ψ => ?_, ?_⟩
      · have : (c.chart ψ).target ∩ (c.chart ψ).symm ⁻¹' (Pt.base ⁻¹' φ.1.source ∩ c.chart φ ⁻¹' V) =
            ((ψ.1.target ∩ ψ.1.symm ⁻¹' φ.1.source) ×ˢ univ) ∩ (c.chart φ ∘ (c.chart ψ).symm) ⁻¹' V := by
          ext y
          exact ⟨fun h => ⟨⟨⟨h.1.1, h.2.1⟩, trivial⟩, h.2.2⟩, fun h => ⟨⟨h.1.1.1, trivial⟩, h.1.1.2, h.2⟩⟩
        rw [this]
        exact (c.change_smooth ψ φ).continuousOn.isOpen_inter_preimage
          ((ψ.1.isOpen_inter_preimage_symm φ.1.open_source).prod isOpen_univ) hV
      · ext e; exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    continuousOn_invFun := by
      refine (continuousOn_open_iff (φ.1.open_target.prod isOpen_univ)).2 fun O hO => hO φ }

lemma homeo_coe (φ : Ch m M) : (letI := c.top; (c.homeo φ).toPartialEquiv) = c.chart φ := rfl

/-- The chart of `M` at `p`. -/
def at' [IsManifold 𝓘(ℝ, E m) ∞ M] (p : M) : Ch m M := ⟨chartAt (E m) p, chart_mem_maximalAtlas p⟩

lemma mem_at' [IsManifold 𝓘(ℝ, E m) ∞ M] (p : M) : p ∈ (at' (m := m) p).1.source := mem_chart_source _ p

variable [IsManifold 𝓘(ℝ, E m) ∞ M]

/-- The atlas of all `Tφ`. -/
@[reducible] def charted : @ChartedSpace (E m × E m) _ (Pt Fib) c.top :=
  letI := c.top
  { atlas := range c.homeo
    chartAt := fun e => c.homeo (at' e.base)
    mem_chart_source := fun e => mem_at' (m := m) e.base
    chart_mem_atlas := fun e => mem_range_self _ }

theorem manifold : letI := c.top; letI := c.charted; IsManifold 𝓘(ℝ, E m × E m) ∞ (Pt Fib) := by
  let _ := c.top; let _ := c.charted
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
  have h := c.change_smooth φ ψ
  refine h.mono ?_
  rintro y ⟨hy, -⟩
  have h1 : y ∈ ((c.homeo φ).symm ≫ₕ c.homeo ψ).source := hy
  rw [OpenPartialHomeomorph.trans_source] at h1
  exact ⟨⟨h1.1.1, h1.2⟩, trivial⟩

lemma cont_base : letI := c.top; Continuous (Pt.base : Pt Fib → M) := by
  let _ := c.top
  refine continuous_def.2 fun U hU φ => ?_
  have : (c.chart φ).target ∩ (c.chart φ).symm ⁻¹' (Pt.base ⁻¹' U) =
      (φ.1.target ∩ φ.1.symm ⁻¹' U) ×ˢ univ := by
    ext y; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, trivial⟩, fun h => ⟨⟨h.1.1, trivial⟩, h.1.2⟩⟩
  rw [this]
  exact (φ.1.isOpen_inter_preimage_symm hU).prod isOpen_univ

theorem hausdorff [T2Space M] : letI := c.top; T2Space (Pt Fib) := by
  let _ := c.top
  refine ⟨fun e f hef => ?_⟩
  by_cases h : e.base = f.base
  · let φ : Ch m M := at' e.base
    have he : e ∈ (c.homeo φ).source := mem_at' (m := m) e.base
    have hf : f ∈ (c.homeo φ).source := by
      change f.base ∈ φ.1.source; rw [← h]; exact he
    have hne : c.homeo φ e ≠ c.homeo φ f := fun h => hef ((c.homeo φ).injOn he hf h)
    obtain ⟨U, V, hU, hV, eU, fV, hUV⟩ := t2_separation hne
    refine ⟨_, _, (c.homeo φ).isOpen_inter_preimage hU, (c.homeo φ).isOpen_inter_preimage hV,
      ⟨he, eU⟩, ⟨hf, fV⟩, ?_⟩
    exact (hUV.preimage (c.homeo φ)).mono inter_subset_right inter_subset_right
  · obtain ⟨U, V, hU, hV, eU, fV, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage c.cont_base, hV.preimage c.cont_base, eU, fV, hUV.preimage _⟩

theorem countable_base [SecondCountableTopology M] :
    letI := c.top; SecondCountableTopology (Pt Fib) := by
  let _ := c.top; let _ := c.charted
  obtain ⟨s, hs, h⟩ := TopologicalSpace.countable_cover_nhds (α := M)
    (f := fun p => (chartAt (E m) p).source) fun p => (chartAt (E m) p).open_source.mem_nhds (mem_chart_source _ p)
  refine ChartedSpace.secondCountable_of_countable_cover (E m × E m)
    (s := (fun p => (⟨p, 0⟩ : Pt Fib)) '' s) ?_ (hs.image _)
  refine eq_univ_of_forall fun e => ?_
  obtain ⟨p, hp, hep⟩ := mem_iUnion₂.1 (h.symm ▸ mem_univ e.base : e.base ∈ ⋃ x ∈ s, _)
  exact mem_iUnion₂.2 ⟨⟨p, 0⟩, mem_image_of_mem _ hp, hep⟩

lemma homeo_mem (φ : Ch m M) : letI := c.top; letI := c.charted
    c.homeo φ ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib) := by
  let _ := c.top; let _ := c.charted; have _ := c.manifold
  exact subset_maximalAtlas (mem_range_self φ)

lemma compat {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (_ : TopologicalSpace X)
    (_ : ChartedSpace V X) {e e' : OpenPartialHomeomorph X V} (he : e ∈ maximalAtlas 𝓘(ℝ, V) ∞ X)
    (he' : e' ∈ maximalAtlas 𝓘(ℝ, V) ∞ X) : e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ 𝓘(ℝ, V) :=
  StructureGroupoid.compatible_of_mem_maximalAtlas he he'

/-- The topology and the atlas are the only ones for which all `Tφ` are charts. -/
theorem unique (t : TopologicalSpace (Pt Fib)) (s : ChartedSpace (E m × E m) (Pt Fib))
    (hm : IsManifold 𝓘(ℝ, E m × E m) ∞ (Pt Fib))
    (h : ∀ φ, ∃ e ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e.toPartialEquiv = c.chart φ) :
    t = c.top ∧ ∀ e : PartialEquiv (Pt Fib) (E m × E m),
      (∃ e' ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e'.toPartialEquiv = e) ↔
      letI := c.top; letI := c.charted
      ∃ e' ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e'.toPartialEquiv = e := by
  have ht : t = c.top := by
    refine TopologicalSpace.ext (funext fun O => propext ⟨fun hO φ => ?_, fun hO => ?_⟩)
    · obtain ⟨e, -, he⟩ := h φ
      rw [← he]; exact e.isOpen_inter_preimage_symm hO
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨e, -, he⟩ := h (at' x.base)
      have h1 := e.isOpen_inter_preimage (hO (at' x.base))
      have hs : e.source = Pt.base ⁻¹' (at' (m := m) x.base).1.source := by
        change e.toPartialEquiv.source = _; rw [he]; rfl
      have hxs : x ∈ e.source := by rw [hs]; exact mem_at' (m := m) x.base
      refine mem_of_superset (h1.mem_nhds ⟨hxs, ?_⟩) ?_
      · change e.toPartialEquiv x ∈ (c.chart _).target ∩ (c.chart _).symm ⁻¹' O
        rw [he]
        have hx' : x ∈ (c.chart (at' x.base)).source := mem_at' (m := m) x.base
        refine ⟨(c.chart _).map_source hx', ?_⟩
        change (c.chart _).symm _ ∈ O
        rwa [(c.chart _).left_inv hx']
      · rintro y ⟨hy, -, hy'⟩
        have hy2 : y ∈ (c.chart (at' x.base)).source := by rw [← he]; exact hy
        change (c.chart (at' x.base)).symm (e.toPartialEquiv y) ∈ O at hy'
        rwa [he, (c.chart _).left_inv hy2] at hy'
  subst ht
  refine ⟨rfl, fun e => ?_⟩
  -- an atlas that contains all `Tφ` is compatible with the atlas of all `Tφ`, and conversely
  let _ := c.top
  have h1 : ∀ φ, c.homeo φ ∈ @maximalAtlas _ _ _ _ _ _ _ 𝓘(ℝ, E m × E m) ∞ (Pt Fib) _ s := by
    intro φ
    obtain ⟨e, he, h2⟩ := h φ
    have : e = c.homeo φ := OpenPartialHomeomorph.toPartialEquiv_injective h2
    rwa [← this]
  have sub : ∀ e' : OpenPartialHomeomorph (Pt Fib) (E m × E m),
      e' ∈ @maximalAtlas _ _ _ _ _ _ _ 𝓘(ℝ, E m × E m) ∞ (Pt Fib) _ s →
      e' ∈ @maximalAtlas _ _ _ _ _ _ _ 𝓘(ℝ, E m × E m) ∞ (Pt Fib) _ c.charted := by
    intro e' he'
    refine (@mem_maximalAtlas_iff _ _ _ _ c.charted _ _).2 ?_
    rintro _ ⟨φ, rfl⟩
    exact ⟨@StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ _ _ _ _ he' (h1 φ),
      @StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ _ _ _ _ (h1 φ) he'⟩
  refine ⟨fun ⟨e', he', h2⟩ => ⟨e', sub e' he', h2⟩, fun ⟨e', he', h2⟩ => ⟨e', ?_, h2⟩⟩
  refine (@mem_maximalAtlas_iff _ _ _ _ s _ _).2 fun f hf => ?_
  have hf' := sub f (@StructureGroupoid.subset_maximalAtlas _ _ _ _ s _ hm.toHasGroupoid _ hf)
  exact ⟨compat _ c.charted he' hf', compat _ c.charted hf' he'⟩

/-! ### Smooth maps into and out of the total space -/

lemma homeo_smooth (φ : Ch m M) : letI := c.top; letI := c.charted
    ContMDiffOn 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) ∞ (c.homeo φ) (Pt.base ⁻¹' φ.1.source) := by
  let _ := c.top; let _ := c.charted; have _ := c.manifold
  exact contMDiffOn_of_mem_maximalAtlas (c.homeo_mem φ)

lemma symm_smooth (φ : Ch m M) : letI := c.top; letI := c.charted
    ContMDiffOn 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) ∞ (c.homeo φ).symm (φ.1.target ×ˢ univ) := by
  let _ := c.top; let _ := c.charted; have _ := c.manifold
  exact contMDiffOn_symm_of_mem_maximalAtlas (c.homeo_mem φ)

/-- In the charts `π` is `(x, v) ↦ x`. -/
theorem base_smooth : letI := c.top; letI := c.charted
    ContMDiff 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) ∞ (Pt.base : Pt Fib → M) := by
  let _ := c.top; let _ := c.charted
  intro e
  let φ : Ch m M := at' e.base
  have he : e.base ∈ φ.1.source := mem_at' (m := m) e.base
  have h1 := (c.homeo_smooth φ).contMDiffAt ((c.homeo φ).open_source.mem_nhds he)
  have h2 : ContMDiffAt 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) ∞ (fun y : E m × E m => φ.1.symm y.1) (c.homeo φ e) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas φ.2).contMDiffAt
      (φ.1.open_target.mem_nhds (φ.1.map_source he))).comp (c.homeo φ e)
        (contDiff_fst.contMDiff.contMDiffAt)
  refine (h2.comp e h1).congr_of_eventuallyEq ?_
  filter_upwards [(c.homeo φ).open_source.mem_nhds he] with f hf
  exact (φ.1.left_inv hf).symm

/-- The derivative of `Tφ` is `(Dφ ∘ Dπ, _)`. -/
lemma base_deriv (φ : Ch m M) (e : Pt Fib) (he : e.base ∈ φ.1.source) (ξ : E m × E m) :
    letI := c.top; letI := c.charted
    (mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 e.base
      (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Pt.base : Pt Fib → M) e ξ) : E m) =
    (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) (c.homeo φ) e ξ : E m × E m).1 := by
  let _ := c.top; let _ := c.charted
  have d1 : MDifferentiableAt 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 e.base :=
    (contMDiffAt_of_mem_maximalAtlas φ.2 he).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Pt.base : Pt Fib → M) e :=
    (c.base_smooth e).mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) (c.homeo φ) e :=
    ((c.homeo_smooth φ).contMDiffAt ((c.homeo φ).open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have d4 : HasMFDerivAt 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Prod.fst : E m × E m → E m) (c.homeo φ e)
      (ContinuousLinearMap.fst ℝ (E m) (E m)) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_fst
  have h1 := d1.hasMFDerivAt.comp e d2.hasMFDerivAt
  have h2 := d4.comp e d3.hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) ξ

theorem submersion (e : Pt Fib) : letI := c.top; letI := c.charted
    Surjective (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Pt.base : Pt Fib → M) e) := by
  let _ := c.top; let _ := c.charted; have _ := c.manifold
  intro w
  let φ : Ch m M := at' e.base
  have he : e.base ∈ φ.1.source := mem_at' (m := m) e.base
  have D1 : (c.homeo φ).MDifferentiable 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) :=
    ⟨(c.homeo_smooth φ).mdifferentiableOn (by simp), (c.symm_smooth φ).mdifferentiableOn (by simp)⟩
  have D2 : φ.1.MDifferentiable 𝓘(ℝ, E m) 𝓘(ℝ, E m) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas φ.2).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas φ.2).mdifferentiableOn (by simp)⟩
  obtain ⟨ξ, hξ⟩ := D1.mfderiv_surjective (x := e) he
    ((mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 e.base w, 0) : E m × E m)
  refine ⟨ξ, D2.mfderiv_injective he ?_⟩
  refine (c.base_deriv φ e he ξ).trans ?_
  rw [hξ]

/-- The maps `(p, v) ↦ (Tφ)⁻¹(φ(p), v)` are frames. -/
def frame (φ : Ch m M) : @Frame ℝ _ M _ Fib _ _ c.top φ.1.source m :=
  letI := c.top
  { equiv := fun p => (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.trans (c.L φ p p.2).symm
    cont := by
      have h : Continuous fun q : φ.1.source × (Fin m → ℝ) =>
          (c.homeo φ).symm (φ.1 q.1, WithLp.toLp 2 q.2) := by
        refine (c.homeo φ).continuousOn_symm.comp_continuous ?_ fun q => ⟨φ.1.map_source q.1.2, trivial⟩
        exact ((φ.1.continuousOn.comp_continuous continuous_subtypeVal fun p => p.2).comp
          continuous_fst).prodMk ((PiLp.continuous_toLp 2 _).comp continuous_snd)
      exact h.congr fun q => c.chart_symm q.1.2 _
    cont_symm := by
      have h : Continuous fun e : {e : Pt Fib // e.base ∈ φ.1.source} =>
          WithLp.ofLp (c.homeo φ e.1).2 :=
        (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
          ((c.homeo φ).continuousOn.comp_continuous continuous_subtypeVal fun e => e.2))
      refine h.congr fun e => ?_
      change WithLp.ofLp (c.chart φ ⟨e.1.base, e.1.vec⟩).2 = _
      rw [chart_apply c φ e.2]
      rfl }

/-- A map into the total space is smooth if its two components in a chart are. -/
lemma smooth_into {F H Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace Z] [ChartedSpace H Z] (φ : Ch m M) {f : Z → Pt Fib}
    {z : Z} (hz : (f z).base ∈ φ.1.source)
    (h1 : ContMDiffAt J 𝓘(ℝ, E m) ∞ (fun z => (f z).base) z)
    (h2 : ContMDiffAt J 𝓘(ℝ, E m) ∞ (fun z => (c.chart φ (f z)).2) z) :
    letI := c.top; letI := c.charted; ContMDiffAt J 𝓘(ℝ, E m × E m) ∞ f z := by
  let _ := c.top; let _ := c.charted
  have h3 : ContMDiffAt J 𝓘(ℝ, E m × E m) ∞ (fun z => c.chart φ (f z)) z :=
    ((contMDiffAt_of_mem_maximalAtlas φ.2 hz).comp z h1).prodMk_space h2
  have h4 := (c.symm_smooth φ).contMDiffAt (x := c.chart φ (f z))
    ((φ.1.open_target.prod isOpen_univ).mem_nhds ⟨φ.1.map_source hz, trivial⟩)
  refine (h4.comp z h3).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.preimage_mem_nhds (φ.1.open_source.mem_nhds hz)] with y hy
  exact ((c.chart φ).left_inv hy).symm

/-- A section is smooth if and only if its components in the charts are. -/
theorem section_iff (X : (p : M) → Fib p) : letI := c.top; letI := c.charted
    ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m × E m) ∞ (fun p => (⟨p, X p⟩ : Pt Fib)) ↔
      ∀ φ : Ch m M, ContDiffOn ℝ ∞ (fun x => (c.chart φ ⟨φ.1.symm x, X (φ.1.symm x)⟩).2) φ.1.target := by
  let _ := c.top; let _ := c.charted
  constructor
  · intro h φ
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 := (c.homeo_smooth φ).comp (h.contMDiffOn (s := φ.1.source)) fun p hp => hp
    exact (contDiff_snd (𝕜 := ℝ) (E := E m) (F := E m)).contMDiff.comp_contMDiffOn (h1.comp (contMDiffOn_symm_of_mem_maximalAtlas φ.2)
      fun x hx => φ.1.map_target hx)
  · intro h p
    let φ : Ch m M := at' p
    have hp : p ∈ φ.1.source := mem_at' (m := m) p
    refine c.smooth_into φ hp contMDiffAt_id ?_
    have h1 : ContMDiffAt 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞
        (fun x => (c.chart φ ⟨φ.1.symm x, X (φ.1.symm x)⟩).2) (φ.1 p) :=
      ((h φ).contDiffAt (φ.1.open_target.mem_nhds (φ.1.map_source hp))).contMDiffAt
    refine (h1.comp p (contMDiffAt_of_mem_maximalAtlas φ.2 hp)).congr_of_eventuallyEq ?_
    filter_upwards [φ.1.open_source.mem_nhds hp] with q hq
    simp only [comp_apply]
    rw [φ.1.left_inv hq]

end Coords
end Arche.Lessons.ManifoldForms.Total
