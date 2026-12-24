import Mathlib

/-! Smooth functions and forms of degree two on a compact Riemann surface, and the integral, as in
`geo.riemann-roch.forms`. A Riemann surface is a connected Hausdorff space with an atlas of charts
to `ℂ` whose changes of coordinates are holomorphic (`IsManifold 𝓘(ℂ) 1 X`). A form of degree two
is given by its coefficient `f` of `dx ∧ dy` in every chart. -/

open MeasureTheory Set Topology Filter Laplacian InnerProductSpace Complex
open scoped ContDiff Manifold ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Shared

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The charts of the surface. -/
abbrev Chart (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] := atlas ℂ X

/-- The change of coordinates from `e` to `e'`. -/
def tr (e e' : Chart X) (z : ℂ) : ℂ := e'.1 (e.1.symm z)
/-- The part of the plane where it is defined. -/
def ov (e e' : Chart X) : Set ℂ := (e.1.symm.trans e'.1).source

lemma mem_ov {e e' : Chart X} {z : ℂ} : z ∈ ov e e' ↔ z ∈ e.1.target ∧ e.1.symm z ∈ e'.1.source := by
  simp [ov]

lemma ov_open (e e' : Chart X) : IsOpen (ov e e') := (e.1.symm.trans e'.1).open_source

/-- All partial derivatives exist and are continuous in the coordinates of each chart. -/
def Smooth (u : X → F) : Prop := ∀ e : Chart X, ContDiffOn ℝ ∞ (u ∘ e.1.symm) e.1.target

/-- A smooth form of degree two: its coefficient of `dx ∧ dy` in each chart. -/
structure Form2 (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  den : Chart X → ℂ → F
  smooth : ∀ e, ContDiffOn ℝ ∞ (den e) e.1.target
  change : ∀ e e', ∀ z ∈ ov e e', den e z = ‖deriv (tr e e') z‖^2 • den e' (tr e e' z)

section holo
variable [IsManifold 𝓘(ℂ) 1 X]

lemma tr_holo (e e' : Chart X) : DifferentiableOn ℂ (tr e e') (ov e e') := by
  have h := (contDiffGroupoid 1 𝓘(ℂ)).compatible e.2 e'.2
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℂ 1 (tr e e') (ov e e') := by simpa [contDiffPregroupoid] using! h.1
  exact h1.differentiableOn one_ne_zero

lemma tr_analytic (e e' : Chart X) : AnalyticOnNhd ℂ (tr e e') (ov e e') :=
  (tr_holo e e').analyticOnNhd (ov_open e e')

lemma tr_deriv {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') :
    HasDerivAt (tr e e') (deriv (tr e e') z) z :=
  ((tr_holo e e').differentiableAt ((ov_open e e').mem_nhds hz)).hasDerivAt

lemma tr_maps {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') : tr e e' z ∈ ov e' e := by
  rw [mem_ov] at hz ⊢
  exact ⟨e'.1.map_source hz.2, by
    rw [tr, e'.1.left_inv hz.2]; exact e.1.map_target hz.1⟩

lemma tr_symm {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') :
    e'.1.symm (tr e e' z) = e.1.symm z := e'.1.left_inv (mem_ov.1 hz).2

lemma tr_comp {e e' e'' : Chart X} {z : ℂ} (h1 : z ∈ ov e e') (h2 : z ∈ ov e e'') :
    deriv (tr e e'') z = deriv (tr e' e'') (tr e e' z) * deriv (tr e e') z := by
  have h3 : tr e e' z ∈ ov e' e'' := mem_ov.2 ⟨(mem_ov.1 (tr_maps h1)).1, by
    rw [tr_symm h1]; exact (mem_ov.1 h2).2⟩
  have c := (tr_deriv h3).comp z (tr_deriv h1)
  have : tr e e'' =ᶠ[𝓝 z] tr e' e'' ∘ tr e e' := by
    filter_upwards [(ov_open e e').mem_nhds h1] with y hy
    simp only [Function.comp, tr, e'.1.left_inv (mem_ov.1 hy).2]
  rw [this.deriv_eq, c.deriv]

lemma tr_self {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) : deriv (tr e e) z = 1 := by
  have : tr e e =ᶠ[𝓝 z] id := by
    filter_upwards [e.1.open_target.mem_nhds hz] with y hy using e.1.right_inv hy
  rw [this.deriv_eq, deriv_id]

lemma tr_ne {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') : deriv (tr e e') z ≠ 0 := by
  intro h
  have := tr_comp hz (mem_ov.2 ⟨(mem_ov.1 hz).1, e.1.map_target (mem_ov.1 hz).1⟩ : z ∈ ov e e)
  rw [tr_self (mem_ov.1 hz).1, h, mul_zero] at this
  exact one_ne_zero this

lemma tr_smooth (e e' : Chart X) : ContDiffOn ℝ ∞ (tr e e') (ov e e') := fun z hz =>
  (((tr_analytic e e') z hz).contDiffAt (n := ∞)).restrict_scalars ℝ |>.contDiffWithinAt

lemma dtr_smooth (e e' : Chart X) : ContDiffOn ℝ ∞ (fun z => ‖deriv (tr e e') z‖^2) (ov e e') :=
  fun z hz => ((((tr_analytic e e') z hz).deriv.contDiffAt (n := ∞)).restrict_scalars ℝ).norm_sq ℝ
    |>.contDiffWithinAt

/-- The surface is also a smooth manifold of real dimension two. -/
lemma real_manifold : IsManifold 𝓘(ℝ, ℂ) ∞ X := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have := tr_smooth ⟨e, he⟩ ⟨e', he'⟩
  simpa using! this

lemma smooth_of {u : X → F} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ u) : Smooth u := fun e => by
  have := real_manifold (X := X)
  have h : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.1.symm e.1.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas e.2)
  exact contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn h)

lemma Smooth.at {u : X → F} (hu : Smooth u) (e : Chart X) {z : ℂ} (hz : z ∈ e.1.target) :
    ContDiffAt ℝ ∞ (u ∘ e.1.symm) z := (hu e).contDiffAt (e.1.open_target.mem_nhds hz)

lemma continuous_of_charts {u : X → F} (h : ∀ e : Chart X, ContinuousOn (u ∘ e.1.symm) e.1.target) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  let e : Chart X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx : x ∈ e.1.source := mem_chart_source ℂ x
  have := ((h e).continuousAt (e.1.open_target.mem_nhds (e.1.map_source hx))).comp
    (e.1.continuousAt hx)
  refine this.congr ?_
  filter_upwards [e.1.open_source.mem_nhds hx] with y hy
  simp [e.1.left_inv hy]

lemma Smooth.continuous {u : X → F} (hu : Smooth u) : Continuous u :=
  continuous_of_charts fun e => (hu e).continuousOn

/-! ### Cutting into charts -/

/-- Smooth functions with the sum `1`, each of them `0` outside a compact part of a chart. -/
structure Cutoff (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  ι : Type
  fin : Fintype ι
  chart : ι → Chart X
  χ : ι → X → ℝ
  smooth : ∀ i, Smooth (χ i)
  nonneg : ∀ i x, 0 ≤ χ i x
  sum : ∀ x, ∑ i, χ i x = 1
  supp : ∀ i, tsupport (χ i) ⊆ (chart i).1.source

attribute [instance] Cutoff.fin

lemma exists_cutoff (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] : Nonempty (Cutoff X) := by
  have := real_manifold (X := X)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  let i := s.equivFin
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_univ (X := X))
    (fun k : Fin s.card => (chartAt ℂ (i.symm k).1).source) (fun k => (chartAt ℂ _).open_source)
    (fun x hx => by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨i ⟨y, hy⟩, by simpa using h⟩)
  exact ⟨{ ι := Fin s.card, fin := inferInstance,
           chart := fun k => ⟨chartAt ℂ (i.symm k).1, chart_mem_atlas ℂ _⟩,
           χ := fun k => f k
           smooth := fun k => smooth_of (f k).contMDiff
           nonneg := fun k x => f.nonneg k x
           sum := fun x => by rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ x)
           supp := hf }⟩

namespace Cutoff
variable (c : Cutoff X)

lemma zero {i : c.ι} {x : X} (h : x ∉ (c.chart i).1.source) : c.χ i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => h (c.supp i h')

/-- The coefficient of the form `σ = ∑ χ_i dx_i ∧ dy_i`. -/
def sden (e : Chart X) (z : ℂ) : ℝ :=
  ∑ i, c.χ i (e.1.symm z) * ‖deriv (tr e (c.chart i)) z‖^2

/-- A smooth form that is a positive multiple of `dx ∧ dy` in every chart. -/
def σ : Form2 X ℝ where
  den := c.sden
  smooth e := by
    refine ContDiffOn.sum fun i _ z hz => ContDiffAt.contDiffWithinAt ?_
    by_cases h : e.1.symm z ∈ (c.chart i).1.source
    · have hz' : z ∈ ov e (c.chart i) := mem_ov.2 ⟨hz, h⟩
      exact ((c.smooth i).at e hz).mul ((dtr_smooth _ _).contDiffAt ((ov_open _ _).mem_nhds hz'))
    · have h1 : e.1.symm z ∉ tsupport (c.χ i) := fun h' => h (c.supp i h')
      have h2 : ∀ᶠ y in 𝓝 z, c.χ i (e.1.symm y) = 0 :=
        (e.1.continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.1 h1)
      refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h2] with y hy; simp [hy]
  change e e' z hz := by
    simp only [sden, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tr_symm hz]
    by_cases h : e.1.symm z ∈ (c.chart i).1.source
    · rw [tr_comp hz (mem_ov.2 ⟨(mem_ov.1 hz).1, h⟩), norm_mul, smul_eq_mul]; ring
    · rw [c.zero h]; simp

lemma sden_pos {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) : 0 < c.sden e z := by
  have nn : ∀ i ∈ Finset.univ, 0 ≤ c.χ i (e.1.symm z) * ‖deriv (tr e (c.chart i)) z‖^2 :=
    fun i _ => mul_nonneg (c.nonneg i _) (sq_nonneg _)
  refine (Finset.sum_nonneg nn).lt_of_ne fun h => ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 h.symm
  have : ∑ i, c.χ i (e.1.symm z) = 0 := Finset.sum_eq_zero fun i hi => by
    by_cases h : e.1.symm z ∈ (c.chart i).1.source
    · exact (mul_eq_zero.1 (h0 i hi)).resolve_right
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (tr_ne (mem_ov.2 ⟨hz, h⟩))))
    · exact c.zero h
  rw [c.sum] at this; exact one_ne_zero this

/-- The integral of a form of degree two, as in the text: cut with `χ_i` and add the integrals in
the charts. -/
def integral (ρ : Form2 X F) : F :=
  ∑ i, ∫ z in (c.chart i).1.target, c.χ i ((c.chart i).1.symm z) • ρ.den (c.chart i) z

end Cutoff
end holo
end Arche.Lessons.GeoRiemannRoch.Shared
