import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-!
Definitions for the cluster on Riemann surfaces. A Riemann surface is a type `X` with
`[TopologicalSpace X] [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]`,
and a chart is an element of `Charts X`, the maximal atlas. Meromorphic functions, their orders and
the maps to the sphere are in `Functions.lean`, one-forms are in `Forms.lean`.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Shared

/-- All charts that fit the given ones. -/
abbrev Charts (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Set (OpenPartialHomeomorph X ℂ) := IsManifold.maximalAtlas 𝓘(ℂ) ω X

/-- Holomorphic maps. -/
abbrev Holo {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (f : X → Y) : Prop := ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f

/-- Holomorphic near a point. -/
abbrev HoloAt {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (f : X → Y) (p : X) : Prop := ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f p

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f g : X → Y} {p : X} {e e₁ : OpenPartialHomeomorph X ℂ} {c c₁ : OpenPartialHomeomorph Y ℂ}

/-- The map `f` in the two charts `e` and `c`. -/
def inCharts (e : OpenPartialHomeomorph X ℂ) (c : OpenPartialHomeomorph Y ℂ) (f : X → Y) : ℂ → ℂ :=
  fun z => c (f (e.symm z))

/-- The ramification index: the order of the zero of `f - f p` in charts. It is `0` if `f` is
constant near `p`. -/
def ram (f : X → Y) (p : X) : ℕ :=
  analyticOrderNatAt (fun z => inCharts (chartAt ℂ p) (chartAt ℂ (f p)) f z - chartAt ℂ (f p) (f p))
    (chartAt ℂ p p)

/-- `f` takes each value `d` times, counted with ramification indices, on finite fibres. -/
def IsDegree (f : X → Y) (d : ℕ) : Prop :=
  ∀ q, (f ⁻¹' {q}).Finite ∧ ∑ᶠ p ∈ f ⁻¹' {q}, ram f p = d

/-! ### Holomorphic maps in charts -/

set_option linter.unusedSectionVars false

section charts
variable [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]

lemma holoAt_iff (he : e ∈ Charts X) (hc : c ∈ Charts Y) (hp : p ∈ e.source)
    (hq : f p ∈ c.source) :
    HoloAt f p ↔ ContinuousAt f p ∧ AnalyticAt ℂ (inCharts e c f) (e p) := by
  rw [HoloAt, contMDiffAt_iff_of_mem_maximalAtlas he hc hp hq]
  refine and_congr_right fun _ => ?_
  have : (c.extend 𝓘(ℂ) ∘ f ∘ (e.extend 𝓘(ℂ)).symm) = inCharts e c f := by
    ext z; simp [inCharts]
  rw [this]
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  exact ⟨fun h => h.analyticAt, fun h => h.contDiffAt⟩

lemma HoloAt.analytic (h : HoloAt f p) (he : e ∈ Charts X) (hc : c ∈ Charts Y)
    (hp : p ∈ e.source) (hq : f p ∈ c.source) : AnalyticAt ℂ (inCharts e c f) (e p) :=
  ((holoAt_iff he hc hp hq).mp h).2

/-- A change of coordinates is analytic. -/
lemma change_analytic (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hp : p ∈ e.source)
    (hp₁ : p ∈ e₁.source) : AnalyticAt ℂ (fun z => e₁ (e.symm z)) (e p) :=
  HoloAt.analytic (f := id) contMDiffAt_id he he₁ hp hp₁

lemma near_chart (hp : p ∈ e.source) {P : X → Prop} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∀ᶠ z in 𝓝 (e p), P (e.symm z) := by
  have := e.symm.continuousAt (e.map_source hp)
  rw [ContinuousAt, e.left_inv hp] at this
  exact this.eventually h

lemma near_chart_ne (hp : p ∈ e.source) {P : X → Prop} (h : ∀ᶠ x in 𝓝[≠] p, P x) :
    ∀ᶠ z in 𝓝[≠] (e p), P (e.symm z) := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [near_chart hp h, e.open_target.mem_nhds (e.map_source hp)] with z hz ht hn
  refine hz fun h => hn ?_
  rw [mem_singleton_iff] at h ⊢
  rw [← h, e.right_inv ht]

lemma of_near_chart (hp : p ∈ e.source) {P : X → Prop} (h : ∀ᶠ z in 𝓝 (e p), P (e.symm z)) :
    ∀ᶠ x in 𝓝 p, P x := by
  filter_upwards [(e.continuousAt hp).eventually h, e.open_source.mem_nhds hp] with x hx hs
  rwa [e.left_inv hs] at hx

lemma of_near_chart_ne (hp : p ∈ e.source) {P : X → Prop}
    (h : ∀ᶠ z in 𝓝[≠] (e p), P (e.symm z)) : ∀ᶠ x in 𝓝[≠] p, P x := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [(e.continuousAt hp).eventually h, e.open_source.mem_nhds hp] with x hx hs hn
  rw [e.left_inv hs] at hx
  exact hx fun h => hn (e.injOn hs hp h)

lemma punctured (p : X) : (𝓝[≠] p).NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), False :=
    near_chart_ne (P := fun _ => False) (mem_chart_source ℂ p) (by rw [h]; trivial)
  exact (inferInstance : (𝓝[≠] (chartAt ℂ p p)).NeBot).ne (by simpa using this)

/-- The derivative of a change of coordinates has no zeros. -/
lemma change_deriv (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hp : p ∈ e.source)
    (hp₁ : p ∈ e₁.source) : deriv (fun z => e₁ (e.symm z)) (e p) ≠ 0 := by
  have a := (change_analytic he he₁ hp hp₁).differentiableAt.hasDerivAt
  have b := (change_analytic he₁ he hp₁ hp).differentiableAt.hasDerivAt
  have v : (fun z => e₁ (e.symm z)) (e p) = e₁ p := by simp [e.left_inv hp]
  have k := HasDerivAt.comp (e p) (h₂ := fun z => e (e₁.symm z)) (v ▸ b) a
  have i : (fun z => e (e₁.symm z)) ∘ (fun z => e₁ (e.symm z)) =ᶠ[𝓝 (e p)] id := by
    filter_upwards [near_chart hp (e₁.open_source.mem_nhds hp₁),
      e.open_target.mem_nhds (e.map_source hp)] with z hz ht
    simp [e₁.left_inv hz, e.right_inv ht]
  have := (k.congr_of_eventuallyEq i.symm).unique (hasDerivAt_id _)
  intro z
  simp [z] at this

/-- The order of `f - f p` is the same in all charts. -/
lemma order_change (h : HoloAt f p) (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hc : c ∈ Charts Y)
    (hc₁ : c₁ ∈ Charts Y) (hp : p ∈ e.source) (hp₁ : p ∈ e₁.source) (hq : f p ∈ c.source)
    (hq₁ : f p ∈ c₁.source) :
    analyticOrderAt (fun z => inCharts e₁ c₁ f z - c₁ (f p)) (e₁ p) =
      analyticOrderAt (fun z => inCharts e c f z - c (f p)) (e p) := by
  let σ := fun z => c₁ (c.symm z)
  let τ := fun z => e (e₁.symm z)
  let F := inCharts e c f
  have v : τ (e₁ p) = e p := by simp [τ, e₁.left_inv hp₁]
  have w : F (e p) = c (f p) := by simp [F, inCharts, e.left_inv hp]
  have w' : σ (c (f p)) = c₁ (f p) := by simp [σ, c.left_inv hq]
  have aF : AnalyticAt ℂ F (e p) := h.analytic he hc hp hq
  have aσ : AnalyticAt ℂ σ (c (f p)) := change_analytic hc hc₁ hq hq₁
  have aτ : AnalyticAt ℂ τ (e₁ p) := change_analytic he₁ he hp₁ hp
  have cont := h.continuousAt
  have eq : (fun z => inCharts e₁ c₁ f z - c₁ (f p)) =ᶠ[𝓝 (e₁ p)]
      (((fun y => σ y - σ (c (f p))) ∘ F) ∘ τ) := by
    filter_upwards [near_chart hp₁ (e.open_source.mem_nhds hp),
      near_chart hp₁ (cont (c.open_source.mem_nhds hq))] with z hz hy
    have hy' : f (e₁.symm z) ∈ c.source := hy
    simp [inCharts, σ, τ, F, e.left_inv hz, c.left_inv hy', c.left_inv hq]
  rw [analyticOrderAt_congr eq,
    analyticOrderAt_comp_of_deriv_ne_zero aτ (change_deriv he₁ he hp₁ hp), v,
    AnalyticAt.analyticOrderAt_comp (by rw [w]; exact aσ.sub analyticAt_const) aF, w]
  rw [aσ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (change_deriv hc hc₁ hq hq₁), one_mul]

lemma ram_eq (h : HoloAt f p) (he : e ∈ Charts X) (hc : c ∈ Charts Y) (hp : p ∈ e.source)
    (hq : f p ∈ c.source) :
    ram f p = analyticOrderNatAt (fun z => inCharts e c f z - c (f p)) (e p) := by
  unfold ram analyticOrderNatAt
  rw [order_change h he (IsManifold.chart_mem_maximalAtlas p) hc
    (IsManifold.chart_mem_maximalAtlas _) hp (mem_chart_source _ _) hq (mem_chart_source _ _)]

/-- Ramification indices multiply in a composition. -/
lemma ram_comp {g : Y → Z} (hg : HoloAt g (f p)) (hf : HoloAt f p) :
    ram (g ∘ f) p = ram g (f p) * ram f p := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hY := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (f p)
  have hZ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (g (f p))
  have aF := hf.analytic hX hY (mem_chart_source _ _) (mem_chart_source _ _)
  have aG := hg.analytic hY hZ (mem_chart_source _ _) (mem_chart_source _ _)
  have w : inCharts (chartAt ℂ p) (chartAt ℂ (f p)) f (chartAt ℂ p p) = chartAt ℂ (f p) (f p) := by
    simp [inCharts]
  unfold ram analyticOrderNatAt
  rw [← ENat.toNat_mul]
  have := AnalyticAt.analyticOrderAt_comp (z₀ := chartAt ℂ p p)
    (g := inCharts (chartAt ℂ p) (chartAt ℂ (f p)) f)
    (f := fun z => inCharts (chartAt ℂ (f p)) (chartAt ℂ (g (f p))) g z
      - chartAt ℂ (g (f p)) (g (f p))) (by rw [w]; exact aG.sub analyticAt_const) aF
  rw [w] at this
  rw [← this]
  congr 1
  refine analyticOrderAt_congr ?_
  filter_upwards [near_chart (mem_chart_source ℂ p)
    (hf.continuousAt ((chartAt ℂ (f p)).open_source.mem_nhds (mem_chart_source ℂ (f p))))]
    with z hz
  have hz' : f ((chartAt ℂ p).symm z) ∈ (chartAt ℂ (f p)).source := hz
  simp [inCharts, (chartAt ℂ (f p)).left_inv hz']

/-! ### The identity theorem -/

lemma germ_eq [T2Space Y] (hf : HoloAt f p) (hg : HoloAt g p) (h : ∃ᶠ x in 𝓝[≠] p, f x = g x) :
    f =ᶠ[𝓝 p] g := by
  have hp : f p = g p := by
    by_contra hn
    refine h ?_
    have := (hf.continuousAt.prodMk hg.continuousAt).eventually
      ((isClosed_diagonal.isOpen_compl).mem_nhds (show (f p, g p) ∈ (diagonal Y)ᶜ from hn))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun x hx he => hx he
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hY := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (f p)
  have sp := mem_chart_source ℂ p
  have sq := mem_chart_source ℂ (f p)
  have aF := hf.analytic hX hY sp sq
  have aG := hg.analytic hX hY sp (hp ▸ sq)
  have fr : ∃ᶠ z in 𝓝[≠] (chartAt ℂ p p), inCharts (chartAt ℂ p) (chartAt ℂ (f p)) f z
      = inCharts (chartAt ℂ p) (chartAt ℂ (f p)) g z := by
    intro hn
    refine h (of_near_chart_ne sp ?_)
    filter_upwards [hn] with z hz he
    exact hz (by simp [inCharts, he])
  have ev := (aF.frequently_eq_iff_eventually_eq aG).mp fr
  have : ∀ᶠ x in 𝓝 p, chartAt ℂ (f p) (f x) = chartAt ℂ (f p) (g x) :=
    of_near_chart sp ev
  filter_upwards [this, hf.continuousAt ((chartAt ℂ (f p)).open_source.mem_nhds sq),
    hg.continuousAt ((chartAt ℂ (f p)).open_source.mem_nhds (hp ▸ sq))] with x hx h1 h2
  exact (chartAt ℂ (f p)).injOn h1 h2 hx

/-- The identity theorem on a connected surface. -/
theorem identity [T2Space Y] [PreconnectedSpace X] (hf : Holo f) (hg : Holo g)
    (h : ∃ᶠ x in 𝓝[≠] p, f x = g x) : f = g := by
  let S := {x | f =ᶠ[𝓝 x] g}
  have o : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx => eventually_eventually_nhds.mpr hx
  have cl : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hS : x ∈ S
    · exact hS
    refine germ_eq (hf x) (hg x) ?_
    have : ∃ᶠ y in 𝓝[≠] x, y ∈ S := by
      rw [frequently_nhdsWithin_iff]
      refine (mem_closure_iff_frequently.mp hx).mono fun y hy => ⟨hy, fun e => hS ?_⟩
      rw [mem_singleton_iff] at e
      exact e ▸ hy
    exact this.mono fun y (hy : f =ᶠ[𝓝 y] g) => hy.eq_of_nhds
  have := IsClopen.eq_univ ⟨cl, o⟩ ⟨p, germ_eq (hf p) (hg p) h⟩
  ext x
  exact EventuallyEq.eq_of_nhds (show x ∈ S from this ▸ mem_univ x)

/-- A nonconstant map does not take the value `q` near `p`, except perhaps at `p`. -/
lemma eventually_ne [T2Space Y] [PreconnectedSpace X] (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q)
    (p : X) (q : Y) : ∀ᶠ x in 𝓝[≠] p, f x ≠ q := by
  by_contra h
  exact hn ⟨q, congrFun (identity hf (contMDiff_const (c := q)) h)⟩

lemma ram_pos [T2Space Y] [PreconnectedSpace X] (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q)
    (p : X) : 0 < ram f p := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hY := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (f p)
  have sp := mem_chart_source ℂ p
  have sq := mem_chart_source ℂ (f p)
  have aF := (HoloAt.analytic (hf p) hX hY sp sq).sub (analyticAt_const (v := chartAt ℂ (f p) (f p)))
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rcases ENat.toNat_eq_zero.mp h0 with h | h
  · refine aF.analyticOrderAt_ne_zero.mpr ?_ h
    simp [inCharts]
  · have ev : ∀ᶠ x in 𝓝 p, chartAt ℂ (f p) (f x) - chartAt ℂ (f p) (f p) = 0 :=
      of_near_chart sp (analyticOrderAt_eq_top.mp h)
    have : ∀ᶠ x in 𝓝[≠] p, False := by
      filter_upwards [eventually_ne hf hn p (f p), ev.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds
          ((hf p).continuousAt ((chartAt ℂ (f p)).open_source.mem_nhds sq))] with x h1 h2 h3
      exact h1 ((chartAt ℂ (f p)).injOn h3 sq (sub_eq_zero.mp h2))
    exact (punctured p).ne (by simpa using this)

/-! ### Local form -/

/-- A chart followed by an analytic function with nonzero derivative is a chart. Its image can be
any small disc. -/
lemma sub_chart {φ : ℂ → ℂ} (he : e ∈ Charts X) (hp : p ∈ e.source) (hφ : AnalyticAt ℂ φ (e p))
    (h' : deriv φ (e p) ≠ 0) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ u ∈ Charts X, p ∈ u.source ∧ u.source ⊆ e.source ∩ V ∧
      (∀ x ∈ u.source, u x = φ (e x)) ∧ u.target = ball (φ (e p)) r := by
  have hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv h'
  let R := hs.toOpenPartialHomeomorph φ
  have hR : ⇑R = φ := hs.toOpenPartialHomeomorph_coe
  have mR : e p ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have good : ∀ᶠ z in 𝓝 (e p), AnalyticAt ℂ φ z ∧ deriv φ z ≠ 0 :=
    hφ.eventually_analyticAt.and (hφ.deriv.continuousAt.eventually_ne h')
  obtain ⟨W, hW, oW, mW⟩ := _root_.eventually_nhds_iff.mp good
  let T := (e.trans (R.restrOpen W oW)).restrOpen (interior V) isOpen_interior
  have cT : ∀ x, T x = φ (e x) := fun x => by simp [T, hR]
  have sT : ∀ x, x ∈ T.source ↔ (x ∈ e.source ∧ e x ∈ R.source ∧ e x ∈ W) ∧ x ∈ interior V := by
    intro x; simp [T]
  have mT : p ∈ T.source := (sT p).mpr ⟨⟨hp, mR, mW⟩, mem_interior_iff_mem_nhds.mpr hV⟩
  have tT : T.target ∈ 𝓝 (φ (e p)) := by
    rw [← cT]; exact T.open_target.mem_nhds (T.map_source mT)
  obtain ⟨r₀, h₀, hb⟩ := Metric.mem_nhds_iff.mp tT
  refine ⟨r₀, h₀, fun r hr hr₀ => ?_⟩
  let u := (T.symm.restrOpen (ball (φ (e p)) r) isOpen_ball).symm
  have cu : ∀ x, u x = φ (e x) := fun x => by rw [← cT]; simp [u]
  have su : ∀ x, x ∈ u.source → x ∈ T.source := fun x hx => by
    simp only [u, OpenPartialHomeomorph.symm_source] at hx
    have := (T.symm.restrOpen (ball (φ (e p)) r) isOpen_ball).symm.map_source hx
    simp at hx
    exact hx.1
  have tu : u.target = ball (φ (e p)) r := by
    have : u.target = T.target ∩ ball (φ (e p)) r := by simp [u]
    rw [this, inter_eq_right]
    exact (ball_subset_ball hr₀).trans hb
  refine ⟨u, ?_, ?_, ?_, fun x _ => cu x, tu⟩
  · rw [Charts, IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · intro x hx
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (sT x).mp (su x hx)
      have a : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (e x) := (hW _ h3).1.contDiffAt.contMDiffAt
      have b := ContMDiffAt.comp x a (contMDiffAt_of_mem_maximalAtlas he h1)
      exact (b.congr_of_eventuallyEq (.of_forall cu)).contMDiffWithinAt
    · intro y hy
      have hx := su _ (u.map_target hy)
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (sT _).mp hx
      have eu : ⇑u.symm = fun y => e.symm (R.symm y) := by ext y; simp [u, T]
      have yy : φ (e (u.symm y)) = y := by rw [← cu, u.right_inv hy]
      have yR : y ∈ R.target := by
        rw [← yy, ← hR]; exact R.map_source h2
      have ye : e (u.symm y) = R.symm y := by
        conv_rhs => rw [← yy, ← hR, R.left_inv h2]
      have a : ContDiffAt ℂ ω R.symm y := by
        refine R.contDiffAt_symm_deriv (f₀' := deriv φ (R.symm y)) ?_ yR ?_ ?_
        · rw [← ye]; exact (hW _ h3).2
        · rw [hR, ← ye]; exact (hW _ h3).1.differentiableAt.hasDerivAt
        · rw [hR, ← ye]; exact (hW _ h3).1.contDiffAt
      rw [eu]
      refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.comp y (g := e.symm) ?_ a.contMDiffAt)
      refine contMDiffAt_symm_of_mem_maximalAtlas he ?_
      rw [← ye]; exact e.map_source h1
  · have : p ∈ T.source ∩ T ⁻¹' ball (φ (e p)) r := ⟨mT, by simp [cT, hr]⟩
    simpa [u] using this
  · intro x hx
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (sT x).mp (su x hx)
    exact ⟨h1, interior_subset h4⟩

/-- A nonzero analytic function has an `n`-th root nearby. -/
lemma exists_root {G : ℂ → ℂ} {a : ℂ} (hG : AnalyticAt ℂ G a) (h0 : G a ≠ 0) {n : ℕ}
    (hn : n ≠ 0) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ H a ≠ 0 ∧ ∀ z, H z ^ n = G z := by
  refine ⟨fun z => G a ^ ((n : ℂ)⁻¹) * (G z / G a) ^ ((n : ℂ)⁻¹), ?_, ?_, fun z => ?_⟩
  · have d : AnalyticAt ℂ (fun z => G z / G a) a := hG.div analyticAt_const h0
    exact analyticAt_const.mul (d.cpow analyticAt_const (by simp [h0]))
  · simp [h0]
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

/-- The local form: if `c` is a chart at `f p` with `c (f p) = 0`, then in a suitable chart `u`
at `p` the map is `z ↦ z ^ ram f p`. The chart lies in a given neighbourhood of `p`, and its
image is any small disc. -/
theorem local_form (hf : HoloAt f p) (hr : ram f p ≠ 0) (hc : c ∈ Charts Y)
    (hq : f p ∈ c.source) (h0 : c (f p) = 0) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ u ∈ Charts X, p ∈ u.source ∧ u.source ⊆ V ∧ u p = 0 ∧
      u.target = ball 0 r ∧ ∀ x ∈ u.source, f x ∈ c.source ∧ c (f x) = u x ^ ram f p := by
  let e := chartAt ℂ p
  have he : e ∈ Charts X := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have re := ram_eq hf he hc hp hq
  have aF := (hf.analytic he hc hp hq).sub (analyticAt_const (v := c (f p)))
  have ot : analyticOrderAt (fun z => inCharts e c f z - c (f p)) (e p) ≠ ⊤ := by
    intro h; rw [re, analyticOrderNatAt, h] at hr; exact hr rfl
  obtain ⟨G, aG, hG, eG⟩ := (aF.analyticOrderNatAt_eq_iff ot).mp re.symm
  obtain ⟨H, aH, nH, pH⟩ := exists_root aG hG hr
  let φ : ℂ → ℂ := fun z => (z - e p) * H z
  have dφ : HasDerivAt φ (H (e p)) (e p) := by
    have := ((hasDerivAt_id (e p)).sub_const (e p)).mul aH.differentiableAt.hasDerivAt
    simp only [id, sub_self, one_mul, zero_mul, add_zero] at this
    exact this
  have aφ : AnalyticAt ℂ φ (e p) := (analyticAt_id.sub analyticAt_const).mul aH
  have φ0 : φ (e p) = 0 := by simp [φ]
  have good : ∀ᶠ x in 𝓝 p, x ∈ V ∧ f x ∈ c.source ∧ c (f x) = φ (e x) ^ ram f p := by
    have hW : ∀ᶠ x in 𝓝 p, f x ∈ c.source := hf.continuousAt (c.open_source.mem_nhds hq)
    refine (show ∀ᶠ x in 𝓝 p, x ∈ V from hV).and (hW.and ?_)
    filter_upwards [(e.continuousAt hp).eventually eG, e.open_source.mem_nhds hp] with x hx hs
    simpa [inCharts, e.left_inv hs, h0, φ, mul_pow, pH] using hx
  obtain ⟨r₀, h₀, k⟩ := sub_chart he hp aφ (by rw [dφ.deriv]; exact nH) good
  refine ⟨r₀, h₀, fun r hr hr₀ => ?_⟩
  obtain ⟨u, hu, pu, su, cu, tu⟩ := k r hr hr₀
  refine ⟨u, hu, pu, fun x hx => (su hx).2.1, (cu p pu).trans φ0, by rw [tu, φ0], fun x hx => ?_⟩
  exact ⟨(su hx).2.2.1, by rw [cu x hx]; exact (su hx).2.2.2⟩

/-- Every chart can be moved so that a given point goes to `0`. -/
lemma centred (q : Y) : ∃ c ∈ Charts Y, q ∈ c.source ∧ c q = 0 := by
  obtain ⟨r, hr, h⟩ := sub_chart (φ := fun z => z - chartAt ℂ q q)
    (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ q)
    (analyticAt_id.sub analyticAt_const) (by simp) univ_mem
  obtain ⟨u, hu, pu, -, cu, -⟩ := h r hr le_rfl
  exact ⟨u, hu, pu, by rw [cu q pu]; simp⟩

/-- If `f` is `z ↦ z ^ n` in some charts at `p` and `f p`, then `n` is the ramification index. -/
lemma ram_of_pow (hf : HoloAt f p) (he : e ∈ Charts X) (hc : c ∈ Charts Y) (hp : p ∈ e.source)
    (hq : f p ∈ c.source) (e0 : e p = 0) (c0 : c (f p) = 0) {n : ℕ}
    (h : ∀ᶠ x in 𝓝 p, c (f x) = e x ^ n) : ram f p = n := by
  rw [ram_eq hf he hc hp hq]
  have : (fun z => inCharts e c f z - c (f p)) =ᶠ[𝓝 (e p)] fun z => z ^ n := by
    filter_upwards [near_chart hp h, e.open_target.mem_nhds (e.map_source hp)] with z hz ht
    simp only [inCharts, c0, sub_zero, hz, e.right_inv ht]
  rw [analyticOrderNatAt, analyticOrderAt_congr this, e0]
  have a : AnalyticAt ℂ (fun z : ℂ => z ^ n) 0 := analyticAt_id.pow n
  rw [(a.analyticOrderAt_eq_natCast (n := n)).mpr ⟨fun _ => 1, analyticAt_const, one_ne_zero,
    .of_forall fun z => by simp⟩]
  rfl

/-- The index is `1` exactly if the derivative in charts is not zero. -/
lemma ram_one (hf : HoloAt f p) (he : e ∈ Charts X) (hc : c ∈ Charts Y) (hp : p ∈ e.source)
    (hq : f p ∈ c.source) (h : deriv (inCharts e c f) (e p) ≠ 0) : ram f p = 1 := by
  rw [ram_eq hf he hc hp hq, analyticOrderNatAt]
  have w : inCharts e c f (e p) = c (f p) := by simp [inCharts, e.left_inv hp]
  rw [← w, (hf.analytic he hc hp hq).analyticOrderAt_sub_eq_one_of_deriv_ne_zero h]
  rfl

/-- Near `p` all other points have the index `1`. -/
lemma ram_near (hf : Holo f) (hr : ram f p ≠ 0) : ∀ᶠ x in 𝓝[≠] p, ram f x = 1 := by
  obtain ⟨c, hc, hq, c0⟩ := centred (f p)
  obtain ⟨r, hr0, h⟩ := local_form (hf p) hr hc hq c0 univ_mem
  obtain ⟨u, hu, pu, -, u0, tu, k⟩ := h r hr0 le_rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (u.open_source.mem_nhds pu), self_mem_nhdsWithin]
    with x hx hn
  have ne : u x ≠ 0 := fun e => hn (u.injOn hx pu (e.trans u0.symm))
  refine ram_one (hf x) hu hc hx (k x hx).1 ?_
  have ev : inCharts u c f =ᶠ[𝓝 (u x)] fun z => z ^ ram f p := by
    filter_upwards [u.open_target.mem_nhds (u.map_source hx)] with z hz
    simp only [inCharts, (k _ (u.map_target hz)).2, u.right_inv hz]
  rw [ev.deriv_eq]
  simp [hr, ne]

end charts

/-! ### The sphere -/

section sphere
open OnePoint

/-- The map `z ↦ 1 / z` of the sphere, with `0` and `∞` interchanged. -/
def flip (x : OnePoint ℂ) : OnePoint ℂ := x.elim ((0 : ℂ) : OnePoint ℂ)
  fun z => if z = 0 then infty else ((z⁻¹ : ℂ) : OnePoint ℂ)

@[simp] lemma flip_infty : flip infty = ((0 : ℂ) : OnePoint ℂ) := rfl
@[simp] lemma flip_zero : flip ((0 : ℂ) : OnePoint ℂ) = infty := by simp [flip]
lemma flip_coe {z : ℂ} (h : z ≠ 0) : flip (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [flip, h]

lemma flip_flip (x : OnePoint ℂ) : flip (flip x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases h : z = 0
    · simp [h]
    · rw [flip_coe h, flip_coe (inv_ne_zero h), inv_inv]

lemma continuous_flip : Continuous flip := by
  have cc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', flip_infty, cc]
    have : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
    refine this.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    exact (flip_coe hz).symm
  | coe z =>
    rw [continuousAt_coe]
    by_cases h : z = 0
    · subst h
      rw [continuousAt_iff_punctured_nhds]
      have : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 infty) := by
        refine tendsto_coe_infty.comp ?_
        rw [cc]; exact tendsto_inv₀_nhdsNE_zero
      simp only [comp_apply, flip_zero]
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (flip_coe hw).symm
    · have : ContinuousAt (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) z :=
        continuous_coe.continuousAt.comp (continuousAt_inv₀ h)
      refine this.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with w hw
      exact (flip_coe hw).symm

/-- `flip` as a homeomorphism. -/
def flipH : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  continuous_toFun := continuous_flip
  continuous_invFun := continuous_flip

/-- The chart `z` on `ℂ`. -/
def finChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

/-- The chart `w = 1 / z` on the complement of `0`, with `w ∞ = 0`. -/
def infChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  flipH.toOpenPartialHomeomorph.trans finChart

@[simp] lemma finChart_symm (z : ℂ) : finChart.symm z = (z : OnePoint ℂ) := rfl
@[simp] lemma finChart_target : finChart.target = univ := by simp [finChart]
@[simp] lemma finChart_source : finChart.source = {infty}ᶜ := by
  simp [finChart, OnePoint.compl_infty]
@[simp] lemma finChart_coe (z : ℂ) : finChart (z : OnePoint ℂ) = z := by
  have := finChart.right_inv (x := z) (by simp)
  simpa using this
lemma infChart_apply (x : OnePoint ℂ) : infChart x = finChart (flip x) := rfl
@[simp] lemma infChart_infty : infChart infty = 0 := by simp [infChart_apply]
lemma infChart_coe {z : ℂ} (h : z ≠ 0) : infChart (z : OnePoint ℂ) = z⁻¹ := by
  rw [infChart_apply, flip_coe h, finChart_coe]
@[simp] lemma infChart_symm (w : ℂ) : infChart.symm w = flip (w : OnePoint ℂ) := rfl
@[simp] lemma infChart_target : infChart.target = univ := by simp [infChart]
@[simp] lemma infChart_source : infChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
  ext x
  have : x ∈ infChart.source ↔ flip x ≠ infty := by simp [infChart, flipH]
  rw [this, mem_compl_iff, mem_singleton_iff, not_iff_not]
  exact ⟨fun h => by rw [← flip_flip x, h, flip_infty], fun h => by simp [h]⟩

open Classical in
/-- The sphere with the two charts `z` and `1 / z`. -/
instance : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {finChart, infChart}
  chartAt x := if x = infty then infChart else finChart
  mem_chart_source x := by
    by_cases h : x = infty
    · simp [h]
    · simp [h]
  chart_mem_atlas x := by by_cases h : x = infty <;> simp [h]

lemma chartAt_infty : chartAt ℂ (infty : OnePoint ℂ) = infChart := ite_eq_left rfl
lemma chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = finChart   := ite_eq_right (coe_ne_infty z)

instance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := by
  have inv : ContDiffOn ℂ ω (fun z : ℂ => z⁻¹) {0}ᶜ := contDiffOn_inv ℂ
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have self (a : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
      ContDiffOn ℂ ω (a.symm.trans a) (a.symm.trans a).source := by
    refine contDiffOn_id.congr fun z hz => ?_
    simp at hz
    simp [a.right_inv hz.1]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact self _
  · refine (inv.mono ?_).congr ?_
    · intro z hz; simpa using hz
    · intro z hz
      have : z ≠ 0 := by simpa using hz
      simp [infChart_coe this]
  · have k (z : ℂ) (hz : z ∈ (infChart.symm.trans finChart).source) : z ≠ 0 := by
      rintro rfl; simp at hz
    refine (inv.mono fun z hz => k z hz).congr fun z hz => ?_
    simp [flip_coe (k z hz)]
  · exact self _

lemma finChart_mem : finChart ∈ Charts (OnePoint ℂ) :=
  chartAt_coe 0 ▸ IsManifold.chart_mem_maximalAtlas _
lemma infChart_mem : infChart ∈ Charts (OnePoint ℂ) :=
  chartAt_infty ▸ IsManifold.chart_mem_maximalAtlas _

/-- The inclusion of the plane is holomorphic. -/
lemma holo_coe : Holo ((↑) : ℂ → OnePoint ℂ) := fun z =>
  contMDiffAt_symm_of_mem_maximalAtlas finChart_mem (by simp)

lemma holo_flip : Holo flip := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine (holoAt_iff infChart_mem finChart_mem (by simp) (by simp)).mpr
      ⟨continuous_flip.continuousAt, ?_⟩
    refine analyticAt_id.congr (.of_forall fun z => ?_)
    simp [inCharts, flip_flip]
  | coe z =>
    have : infChart ∈ Charts (OnePoint ℂ) := infChart_mem
    by_cases h : z = 0
    · subst h
      refine (holoAt_iff finChart_mem infChart_mem (by simp) (by simp)).mpr
        ⟨continuous_flip.continuousAt, ?_⟩
      refine analyticAt_id.congr (.of_forall fun z => ?_)
      simp [inCharts, infChart_apply, flip_flip]
    · refine (holoAt_iff finChart_mem finChart_mem (by simp) (by simp [flip_coe h])).mpr
        ⟨continuous_flip.continuousAt, ?_⟩
      rw [finChart_coe]
      refine (analyticAt_id.inv h).congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with w hw
      simp [inCharts, flip_coe hw]

end sphere
end Arche.Lessons.RiemannSurfaces.Shared
