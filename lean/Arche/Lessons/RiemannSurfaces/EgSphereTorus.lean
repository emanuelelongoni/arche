import Arche.Lessons.RiemannSurfaces.Functions
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
The sphere and the tori as Riemann surfaces, and the meromorphic functions on them.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.EgSphereTorus
open Shared Functions
set_option linter.unusedSectionVars false

/-! ### Meromorphic functions as maps to the sphere -/

section functions
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- `f` is a meromorphic function with the set of poles `P`: the set `P` has no limit points, `f` is
holomorphic outside, and it has a pole in the charts at each point of `P`. The values of `f` on `P`
do not matter. -/
def IsMeromorphic (P : Set X) (f : X → ℂ) : Prop :=
  (∀ x, ¬ AccPt x (𝓟 P)) ∧ (∀ x ∉ P, HoloAt f x) ∧ ∀ p ∈ P, MeroAt f p ∧ ord f p < 0

open Classical in
/-- The map to the sphere with the value `∞` at the poles. -/
def glue (P : Set X) (f : X → ℂ) (x : X) : OnePoint ℂ := if x ∈ P then OnePoint.infty else f x

lemma glue_in {P : Set X} {f : X → ℂ} {x : X} (h : x ∈ P) : glue P f x = OnePoint.infty :=
  ite_eq_left h
lemma glue_out {P : Set X} {f : X → ℂ} {x : X} (h : x ∉ P) : glue P f x = (f x : OnePoint ℂ) :=
  ite_eq_right h

lemma glue_infty (P : Set X) (f : X → ℂ) : glue P f ⁻¹' {OnePoint.infty} = P := by
  ext x
  by_cases h : x ∈ P
  · simp [glue_in h, h]
  · simp [glue_out h, h]

lemma glue_toC (F : X → OnePoint ℂ) : glue (F ⁻¹' {OnePoint.infty}) (toC ∘ F) = F := by
  ext1 x
  by_cases h : F x = OnePoint.infty
  · rw [glue_in h, h]
  · rw [glue_out h]; exact coe_toC h

lemma off {P : Set X} (hP : ∀ x, ¬ AccPt x (𝓟 P)) (x : X) : ∀ᶠ y in 𝓝[≠] x, y ∉ P := by
  have := hP x
  rw [accPt_iff_frequently_nhdsNE] at this
  exact not_frequently.mp this

lemma off' {P : Set X} (hP : ∀ x, ¬ AccPt x (𝓟 P)) {x : X} (hx : x ∉ P) :
    ∀ᶠ y in 𝓝 x, y ∉ P := by
  filter_upwards [eventually_nhdsWithin_iff.mp (off hP x)] with y k
  by_cases e : y = x
  · exact e ▸ hx
  · exact k e

/-- Near a pole `1 / f` is holomorphic, and so is the map to the sphere. -/
lemma pole {P : Set X} {f : X → ℂ} (hP : ∀ x, ¬ AccPt x (𝓟 P)) {p : X} (hp : p ∈ P)
    (hm : MeroAt f p) (ho : ord f p < 0) : HoloAt (glue P f) p := by
  let e := chartAt ℂ p
  have he : e ∈ Charts X := IsManifold.chart_mem_maximalAtlas p
  have pe : p ∈ e.source := mem_chart_source ℂ p
  have ne0 : ∀ᶠ x in 𝓝[≠] p, f x ≠ 0 :=
    of_near_chart_ne pe ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp ho.ne_top)
  have eq : ∀ᶠ x in 𝓝[≠] p, infChart (glue P f x) = f⁻¹ x := by
    filter_upwards [ne0, off hP p] with x h1 h2
    rw [glue_out h2, infChart_coe h1]; rfl
  have k0 : infChart (glue P f (e.symm (e p))) = 0 := by simp [e.left_inv pe, glue_in hp]
  have ka : AnalyticAt ℂ (inCharts e infChart (glue P f)) (e p) := by
    refine AnalyticAt.of_meromorphicOrderAt_pos ?_ k0
    have : ord (fun x => infChart (glue P f x)) p = -ord f p := by rw [ord_congr eq, ord_inv]
    have h2 : 0 < -ord f p := by
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ho.ne_top
      rw [← hn] at ho ⊢
      have : n < 0 := by exact_mod_cast ho
      exact_mod_cast (neg_pos.mpr this)
    rw [← this] at h2; exact h2
  have back : ∀ᶠ x in 𝓝 p, glue P f x = infChart.symm (infChart (glue P f x)) := by
    have : ∀ᶠ x in 𝓝[≠] p, glue P f x ≠ ((0 : ℂ) : OnePoint ℂ) := by
      filter_upwards [ne0, off hP p] with x h1 h2
      rw [glue_out h2]; simpa using h1
    filter_upwards [eventually_nhdsWithin_iff.mp this] with x hx
    by_cases h : x = p
    · simp [h, glue_in hp]
    · exact (infChart.left_inv (by simpa using hx h)).symm
  have cont : ContinuousAt (glue P f) p := by
    have c1 : ContinuousAt (fun x => inCharts e infChart (glue P f) (e x)) p :=
      ContinuousAt.comp (g := inCharts e infChart (glue P f)) ka.continuousAt (e.continuousAt pe)
    have c2 : ContinuousAt (fun x => infChart (glue P f x)) p := by
      refine c1.congr ?_
      filter_upwards [e.open_source.mem_nhds pe] with x hx
      simp [inCharts, e.left_inv hx]
    exact (ContinuousAt.comp (infChart.symm.continuousAt (by simp)) c2).congr
      (back.mono fun x hx => hx.symm)
  exact (holoAt_iff he infChart_mem pe (by simp [glue_in hp])).mpr ⟨cont, ka⟩

/-- A meromorphic function is the same as a holomorphic map to the sphere that is not constantly
`∞`; the poles are the points with the value `∞`. -/
theorem meromorphic_iff [T2Space X] [ConnectedSpace X] (P : Set X) (f : X → ℂ) :
    IsMeromorphic P f ↔ Holo (glue P f) ∧ ∃ x, glue P f x ≠ OnePoint.infty := by
  constructor
  · rintro ⟨hP, hf, hp⟩
    refine ⟨fun x => ?_, ?_⟩
    · by_cases h : x ∈ P
      · exact pole hP h (hp x h).1 (hp x h).2
      · have : HoloAt (fun y => ((f y : ℂ) : OnePoint ℂ)) x :=
          ContMDiffAt.comp x (holo_coe (f x)) (hf x h)
        exact this.congr_of_eventuallyEq ((off' hP h).mono fun y hy => glue_out hy)
    · obtain ⟨x⟩ : Nonempty X := inferInstance
      have := punctured x
      obtain ⟨y, hy⟩ := (off hP x).exists
      exact ⟨y, by simp [glue_out hy]⟩
  · rintro ⟨hF, x₀, hx₀⟩
    have hP : ∀ x, ¬ AccPt x (𝓟 P) := by
      intro x hx
      rw [accPt_iff_frequently_nhdsNE] at hx
      have := identity hF (contMDiff_const (c := OnePoint.infty)) (hx.mono fun y hy => glue_in hy)
      exact hx₀ (congrFun this x₀)
    have key (x) (hx : x ∉ P) : f x = toC (glue P f x) := by rw [glue_out hx, toC_coe]
    refine ⟨hP, fun x hx => ?_, fun p hp => ?_⟩
    · exact (zeroPart (hF x) (by simp [glue_out hx])).congr_of_eventuallyEq
        ((off' hP hx).mono key)
    · have ev : toC ∘ glue P f =ᶠ[𝓝[≠] p] f := (off hP p).mono fun x hx => (key x hx).symm
      refine ⟨(mero_toC hF p).congr ev, ?_⟩
      have hn : ¬ ∃ q, ∀ x, glue P f x = q := by
        rintro ⟨q, hq⟩
        exact hx₀ ((hq x₀).trans ((hq p).symm.trans (glue_in hp)))
      have r := ram_pos hF hn p
      rw [← ord_congr ev, ord_infty (hF p) (glue_in hp) r.ne']
      exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr r)

/-- A meromorphic function is holomorphic near each point, except perhaps at the point. -/
lemma nearHolo {h : X → ℂ} {x : X} (hh : MeroAt h x) : ∀ᶠ y in 𝓝[≠] x, HoloAt h y := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hs := mem_chart_source ℂ x
  refine of_near_chart_ne hs ?_
  filter_upwards [MeromorphicAt.eventually_analyticAt hh, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hs))] with z hz ht
  have m := (chartAt ℂ x).map_target ht
  have : HoloAt (fun y => h ((chartAt ℂ x).symm (chartAt ℂ x y))) ((chartAt ℂ x).symm z) :=
    ContMDiffAt.comp _ (g := fun z => h ((chartAt ℂ x).symm z))
      (by rw [(chartAt ℂ x).right_inv ht]; exact hz.contDiffAt.contMDiffAt)
      (contMDiffAt_of_mem_maximalAtlas he m)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds m] with y hy
  rw [(chartAt ℂ x).left_inv hy]

/-- Every function that is meromorphic in the charts comes from a holomorphic map to the sphere. The
two agree near each point, except perhaps at the point, and at the points where the function is
holomorphic. -/
theorem fill [T2Space X] [ConnectedSpace X] {h : X → ℂ} (hh : Mero h) :
    ∃ F : X → OnePoint ℂ, Holo F ∧ (∃ x, F x ≠ OnePoint.infty) ∧
      (∀ x, toC ∘ F =ᶠ[𝓝[≠] x] h) ∧ (∀ x, F x = OnePoint.infty ↔ ord h x < 0) ∧
      ∀ x, HoloAt h x → F x = h x := by
  let P := {x | ord h x < 0}
  let f : X → ℂ := fun x => limUnder (𝓝[≠] x) h
  have hP : ∀ x, ¬ AccPt x (𝓟 P) := by
    intro x
    rw [accPt_iff_frequently_nhdsNE, not_frequently]
    by_cases ht : ord h x = ⊤
    · filter_upwards [eventually_eventually_nhdsWithin.mpr (ord_eq_top.mp ht),
        self_mem_nhdsWithin] with y hy hn
      rw [isOpen_compl_singleton.nhdsWithin_eq hn] at hy
      have : ord h y = ⊤ := ord_eq_top.mpr (hy.filter_mono nhdsWithin_le_nhds)
      exact fun hP : ord h y < 0 => by rw [this] at hP; exact not_top_lt hP
    · filter_upwards [ord_near (hh x) ht] with y hy hP
      exact absurd (show ord h y < 0 from hP) (by rw [hy]; exact lt_irrefl _)
  have reg (x) {g : X → ℂ} (hg : HoloAt g x) (e : h =ᶠ[𝓝[≠] x] g) : f =ᶠ[𝓝 x] g := by
    have pt {y} (hg : ContinuousAt g y) (e : h =ᶠ[𝓝[≠] y] g) : f y = g y := by
      have := punctured y
      exact (Tendsto.congr' e.symm (hg.tendsto.mono_left nhdsWithin_le_nhds)).limUnder_eq
    have n1 : ∀ᶠ y in 𝓝 x, ContinuousAt g y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp hg).mono fun y hy => hy.continuousAt
    filter_upwards [n1, eventually_nhdsWithin_iff.mp (eventually_eventually_nhdsWithin.mpr e)]
      with y h1 h2
    by_cases hy : y = x
    · subst hy; exact pt h1 e
    · refine pt h1 ?_
      have := h2 hy
      rw [isOpen_compl_singleton.nhdsWithin_eq hy] at this
      exact this.filter_mono nhdsWithin_le_nhds
  have out (x) (hx : x ∉ P) : HoloAt f x ∧ f =ᶠ[𝓝[≠] x] h := by
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    have hs := mem_chart_source ℂ x
    obtain ⟨g, ag, eg⟩ := (MeromorphicAt.meromorphicOrderAt_nonneg_iff (hh x)).mp (not_lt.mp hx)
    have hg : HoloAt (fun y => g (chartAt ℂ x y)) x :=
      ContMDiffAt.comp x (g := g) ag.contDiffAt.contMDiffAt (contMDiffAt_of_mem_maximalAtlas he hs)
    have e : h =ᶠ[𝓝[≠] x] fun y => g (chartAt ℂ x y) := by
      refine of_near_chart_ne hs (P := fun y => h y = g (chartAt ℂ x y)) ?_
      filter_upwards [eg, mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hs))] with z hz ht
      rw [(chartAt ℂ x).right_inv ht]; exact hz
    have r := reg x hg e
    exact ⟨hg.congr_of_eventuallyEq r, (r.filter_mono nhdsWithin_le_nhds).trans e.symm⟩
  have near (x) : f =ᶠ[𝓝[≠] x] h :=
    (nearHolo (hh x)).mono fun y hy => (reg y hy .rfl).eq_of_nhds
  have im : IsMeromorphic P f := by
    refine ⟨hP, fun x hx => (out x hx).1, fun p hp => ⟨(hh p).congr (near p).symm, ?_⟩⟩
    rw [ord_congr (near p)]; exact hp
  obtain ⟨hF, hne⟩ := (meromorphic_iff P f).mp im
  refine ⟨glue P f, hF, hne, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · filter_upwards [near x, off hP x] with y h1 h2
    simp [glue_out h2, h1]
  · have := Set.ext_iff.mp (glue_infty P f) x
    exact this
  · have hn : x ∉ P := by
      have := (HoloAt.analytic hx (IsManifold.chart_mem_maximalAtlas x)
        (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ x)
        (mem_chart_source ℂ _)).meromorphicOrderAt_nonneg
      exact not_lt.mpr this
    rw [glue_out hn, (reg x hx .rfl).eq_of_nhds]

end functions

/-! ### The sphere -/

/-- The sphere, its two charts and their change of coordinates. -/
theorem sphere :
    (𝓝 (OnePoint.infty : OnePoint ℂ)).HasBasis (fun _ : ℝ => True)
      (fun r => ((↑) '' {z : ℂ | r < ‖z‖}) ∪ {OnePoint.infty}) ∧
    (finChart.source = {OnePoint.infty}ᶜ ∧ finChart.target = univ ∧
      ∀ z : ℂ, finChart (z : OnePoint ℂ) = z) ∧
    (infChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ ∧ infChart.target = univ ∧
      infChart OnePoint.infty = 0 ∧ ∀ z : ℂ, z ≠ 0 → infChart (z : OnePoint ℂ) = 1 / z) ∧
    ((finChart.symm.trans infChart).source = {0}ᶜ ∧
      ∀ z : ℂ, z ≠ 0 → (finChart.symm.trans infChart) z = 1 / z) ∧
    atlas ℂ (OnePoint ℂ) = {finChart, infChart} ∧ IsManifold 𝓘(ℂ) ω (OnePoint ℂ) ∧
    T2Space (OnePoint ℂ) ∧ ConnectedSpace (OnePoint ℂ) ∧ CompactSpace (OnePoint ℂ) := by
  refine ⟨?_, ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp, fun z hz => ?_⟩,
    ⟨?_, fun z hz => ?_⟩, rfl, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have b := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).map ((↑) : ℂ → OnePoint ℂ)
    refine (b.sup_pure OnePoint.infty).to_hasBasis ?_ ?_ <;>
    · intro r _
      refine ⟨r, trivial, ?_⟩
      have : (closedBall (0 : ℂ) r)ᶜ = {z : ℂ | r < ‖z‖} := by ext z; simp
      rw [this]
  · rw [infChart_coe hz, one_div]
  · ext z; simp
  · simp [infChart_coe hz]

/-! ### The tori -/

/-- The torus of the lattice `Λ`. -/
abbrev Tor (Λ : Submodule ℤ ℂ) := ℂ ⧸ Λ.toAddSubgroup

section torus
variable {Λ : Submodule ℤ ℂ}

/-- The projection of the plane onto the torus. -/
def proj (Λ : Submodule ℤ ℂ) (z : ℂ) : Tor Λ := (z : ℂ ⧸ Λ.toAddSubgroup)

lemma proj_eq {z w : ℂ} : proj Λ z = proj Λ w ↔ w - z ∈ Λ := by
  rw [proj, proj, QuotientAddGroup.eq, neg_add_eq_sub]; rfl
lemma proj_surj : Surjective (proj Λ) := QuotientAddGroup.mk_surjective
lemma proj_cont : Continuous (proj Λ) := continuous_quot_mk
lemma proj_open : IsOpenMap (proj Λ) := QuotientAddGroup.isOpenMap_coe
lemma proj_add (z : ℂ) {l : ℂ} (h : l ∈ Λ) : proj Λ (z + l) = proj Λ z := by
  rw [proj_eq]; simpa using Λ.neg_mem h

/-- If the open set `D` contains no two equivalent points, the projection is a homeomorphism from
`D` to an open set. This is its inverse. -/
def discChart (D : Set ℂ) (o : IsOpen D) (i : InjOn (proj Λ) D) :
    OpenPartialHomeomorph (Tor Λ) ℂ :=
  (OpenPartialHomeomorph.ofContinuousOpen (i.toPartialEquiv (proj Λ) D)
    proj_cont.continuousOn proj_open o).symm

variable {D : Set ℂ} {o : IsOpen D} {i : InjOn (proj Λ) D}
@[simp] lemma discChart_symm : ⇑(discChart D o i).symm = proj Λ := rfl
@[simp] lemma discChart_target : (discChart D o i).target = D := rfl
@[simp] lemma discChart_source : (discChart D o i).source = proj Λ '' D := rfl

variable [DiscreteTopology Λ]

/-- Different points of the lattice have a distance bounded below. -/
lemma gap (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] : ∃ δ > 0, ∀ l ∈ Λ, ‖l‖ < δ → l = 0 := by
  have : ({0} : Set Λ) ∈ 𝓝 (0 : Λ) := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp this
  refine ⟨δ, hδ, fun l hl hn => ?_⟩
  have : (⟨l, hl⟩ : Λ) ∈ ball (0 : Λ) δ := by simpa [mem_ball_zero_iff] using hn
  exact congrArg Subtype.val (h this)

/-- In a chart the projection is a translation by an element of the lattice near each point. -/
lemma proj_chart {e : OpenPartialHomeomorph (Tor Λ) ℂ} (es : ⇑e.symm = proj Λ) {z : ℂ}
    (hz : proj Λ z ∈ e.source) : ∃ l ∈ Λ, ∀ᶠ w in 𝓝 z, e (proj Λ w) = w + l := by
  obtain ⟨δ, hδ, h⟩ := gap Λ
  have mem (w) (hw : proj Λ w ∈ e.source) :
      e (proj Λ w) - w ∈ Λ :=
    proj_eq.mp (es ▸ e.left_inv hw).symm
  refine ⟨_, mem z hz, ?_⟩
  have c : ContinuousAt (fun w => e (proj Λ w) - w) z :=
    ((e.continuousAt hz).comp proj_cont.continuousAt).sub continuousAt_id
  filter_upwards [Metric.continuousAt_iff'.mp c δ hδ, proj_cont.continuousAt
    (e.open_source.mem_nhds hz)] with w hw hs
  have := h _ (Λ.sub_mem (mem w hs) (mem z hz)) (by rwa [dist_eq_norm] at hw)
  linear_combination this

/-- Two charts differ by a translation by an element of the lattice near each point. -/
lemma change_translation {e e' : OpenPartialHomeomorph (Tor Λ) ℂ} (es : ⇑e.symm = proj Λ)
    (es' : ⇑e'.symm = proj Λ) {z : ℂ} (hz : z ∈ (e.symm.trans e').source) :
    ∃ l ∈ Λ, ∀ᶠ w in 𝓝 z, (e.symm.trans e') w = w + l := by
  have : proj Λ z ∈ e'.source := by
    have := hz; rw [OpenPartialHomeomorph.trans_source] at this; exact es ▸ this.2
  simpa [es] using proj_chart es' this

/-- Small discs contain no two equivalent points. -/
lemma small (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] :
    ∃ r > 0, ∀ a, InjOn (proj Λ) (ball a r) := by
  obtain ⟨δ, hδ, h⟩ := gap Λ
  refine ⟨δ / 2, half_pos hδ, fun a z hz w hw e => ?_⟩
  have : ‖w - z‖ < δ := by
    rw [← dist_eq_norm]
    calc dist w z ≤ dist w a + dist z a := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hw hz
      _ = δ := add_halves δ
  exact (sub_eq_zero.mp (h _ (proj_eq.mp e) this)).symm

/-- The torus with the charts of all discs that contain no two equivalent points. -/
instance : ChartedSpace ℂ (Tor Λ) where
  atlas := {e | ∃ a r, ∃ i : InjOn (proj Λ) (ball a r), e = discChart (ball a r) isOpen_ball i}
  chartAt x := discChart (ball (surjInv proj_surj x) (small Λ).choose) isOpen_ball
    ((small Λ).choose_spec.2 _)
  mem_chart_source x :=
    ⟨surjInv proj_surj x, mem_ball_self (small Λ).choose_spec.1, surjInv_eq _ _⟩
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

lemma atlas_iff {e : OpenPartialHomeomorph (Tor Λ) ℂ} : e ∈ atlas ℂ (Tor Λ) ↔
    ∃ a r, ∃ i : InjOn (proj Λ) (ball a r), e = discChart (ball a r) isOpen_ball i := Iff.rfl

instance : IsManifold 𝓘(ℂ) ω (Tor Λ) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, r, i, rfl⟩ := he
  obtain ⟨a', r', i', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  intro z hz
  obtain ⟨l, -, h⟩ := change_translation rfl rfl hz
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h).contDiffWithinAt

instance : IsClosed (Λ.toAddSubgroup : Set ℂ) := by
  have : DiscreteTopology Λ.toAddSubgroup := ‹DiscreteTopology Λ›
  exact AddSubgroup.isClosed_of_discreteTopology

instance : ConnectedSpace (Tor Λ) := proj_surj.connectedSpace proj_cont

/-- The projection is holomorphic. -/
lemma proj_holo : Holo (proj Λ) := by
  intro z
  let e := chartAt ℂ (proj Λ z)
  have he : e ∈ Charts (Tor Λ) := IsManifold.chart_mem_maximalAtlas _
  have hz : proj Λ z ∈ e.source := mem_chart_source ℂ _
  obtain ⟨l, -, h⟩ := proj_chart rfl hz
  have a : HoloAt (fun w => e (proj Λ w)) z :=
    ContMDiffAt.congr_of_eventuallyEq
      ((contDiffAt_id.add contDiffAt_const : ContDiffAt ℂ ω (fun w => w + l) z).contMDiffAt) h
  have b : HoloAt (fun w => e.symm (e (proj Λ w))) z :=
    ContMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hz)) a
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [proj_cont.continuousAt (e.open_source.mem_nhds hz)] with w hw
  exact (e.left_inv hw).symm

/-- A map from the torus is holomorphic if it is so on the plane. -/
lemma holoAt_of_plane {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : Tor Λ → Y} {z : ℂ}
    (h : HoloAt (f ∘ proj Λ) z) : HoloAt f (proj Λ z) := by
  let e := chartAt ℂ (proj Λ z)
  have he : e ∈ Charts (Tor Λ) := IsManifold.chart_mem_maximalAtlas _
  have hz : proj Λ z ∈ e.source := mem_chart_source ℂ _
  obtain ⟨l, hl, hk⟩ := proj_chart rfl hz
  have hk : e (proj Λ z) = z + l := hk.self_of_nhds
  have a : HoloAt (fun x => e x - l) (proj Λ z) :=
    ContMDiffAt.comp (proj Λ z) (g := fun w : ℂ => w - l)
      (contDiffAt_id.sub contDiffAt_const : ContDiffAt ℂ ω (fun w => w - l) _).contMDiffAt
      (contMDiffAt_of_mem_maximalAtlas he hz)
  have v : e (proj Λ z) - l = z := by rw [hk]; ring
  have b : HoloAt (fun x => (f ∘ proj Λ) (e x - l)) (proj Λ z) :=
    ContMDiffAt.comp (proj Λ z) (g := f ∘ proj Λ) (by rw [v]; exact h) a
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz] with x hx
  have : proj Λ (e x - l) = x := by
    rw [sub_eq_add_neg, proj_add _ (Λ.neg_mem hl)]; exact e.left_inv hx
  simp [this]

lemma holo_of_plane {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : Tor Λ → Y}
    (h : Holo (f ∘ proj Λ)) : Holo f := by
  intro x
  obtain ⟨z, rfl⟩ := proj_surj x
  exact holoAt_of_plane (h z)

/-- The chart of an open set without equivalent points fits the others. -/
lemma discChart_mem : discChart D o i ∈ Charts (Tor Λ) := by
  rw [Charts, IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨fun x hx => ?_, proj_holo.contMDiffOn⟩
  obtain ⟨z, rfl⟩ := proj_surj x
  obtain ⟨l, -, h⟩ := proj_chart rfl hx
  refine ContMDiffAt.contMDiffWithinAt (holoAt_of_plane ?_)
  exact ContMDiffAt.congr_of_eventuallyEq
    ((contDiffAt_id.add contDiffAt_const : ContDiffAt ℂ ω (fun w => w + l) z).contMDiffAt) h

/-- At each point there is a chart in which the projection is the identity. -/
lemma chartFor (z : ℂ) : ∃ e ∈ Charts (Tor Λ), proj Λ z ∈ e.source ∧ e (proj Λ z) = z ∧
    ⇑e.symm = proj Λ ∧ ∀ᶠ w in 𝓝 z, e (proj Λ w) = w := by
  obtain ⟨r, hr, h⟩ := small Λ
  have k (w) (hw : w ∈ ball z r) : discChart (ball z r) isOpen_ball (h z) (proj Λ w) = w :=
    (discChart (ball z r) isOpen_ball (h z)).right_inv hw
  exact ⟨discChart (ball z r) isOpen_ball (h z), discChart_mem, ⟨z, mem_ball_self hr, rfl⟩,
    k z (mem_ball_self hr), rfl, eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) k⟩

lemma ram_proj (z : ℂ) : ram (proj Λ) z = 1 := by
  obtain ⟨e, he, hz, -, -, h⟩ := chartFor (Λ := Λ) z
  have hr : OpenPartialHomeomorph.refl ℂ ∈ Charts ℂ :=
    IsManifold.subset_maximalAtlas (by simp)
  refine ram_one (proj_holo z) hr he (mem_univ _) hz ?_
  have : inCharts (OpenPartialHomeomorph.refl ℂ) e (proj Λ) =ᶠ[𝓝 z] id := h
  rw [show OpenPartialHomeomorph.refl ℂ z = z from rfl, this.deriv_eq]; simp

/-- Near a point the torus is like the plane. -/
lemma near_plane {z : ℂ} {P : Tor Λ → Prop} :
    (∀ᶠ x in 𝓝[≠] (proj Λ z), P x) ↔ ∀ᶠ w in 𝓝[≠] z, P (proj Λ w) := by
  obtain ⟨e, -, hz, ez, es, -⟩ := chartFor (Λ := Λ) z
  constructor
  · intro h; simpa only [ez, es] using near_chart_ne hz h
  · intro h; exact of_near_chart_ne hz (by simpa only [ez, es] using h)

lemma ord_plane (h : Tor Λ → ℂ) (z : ℂ) : ord h (proj Λ z) = meromorphicOrderAt (h ∘ proj Λ) z := by
  obtain ⟨e, he, hz, ez, es, -⟩ := chartFor (Λ := Λ) z
  rw [ord_eq he hz, ez, es]; rfl

lemma mero_plane (h : Tor Λ → ℂ) (z : ℂ) : MeroAt h (proj Λ z) ↔ MeromorphicAt (h ∘ proj Λ) z := by
  obtain ⟨e, he, hz, ez, es, -⟩ := chartFor (Λ := Λ) z
  rw [meroAt_iff he hz, ez, es]; rfl

/-- The meromorphic functions on the torus are the elliptic functions. -/
theorem elliptic (P : Set (Tor Λ)) (h : Tor Λ → ℂ) :
    IsMeromorphic P h ↔ IsMeromorphic (proj Λ ⁻¹' P) (h ∘ proj Λ) := by
  have o1 (z : ℂ) (k : ℂ → ℂ) : ord k z = meromorphicOrderAt k z := rfl
  have o2 (z : ℂ) (k : ℂ → ℂ) : MeroAt k z ↔ MeromorphicAt k z := Iff.rfl
  have acc (z : ℂ) : ¬ AccPt (proj Λ z) (𝓟 P) ↔ ¬ AccPt z (𝓟 (proj Λ ⁻¹' P)) := by
    rw [accPt_iff_frequently_nhdsNE, accPt_iff_frequently_nhdsNE, not_frequently, not_frequently,
      near_plane]; rfl
  unfold IsMeromorphic
  rw [proj_surj.forall, proj_surj.forall, proj_surj.forall]
  refine and_congr (forall_congr' acc) (and_congr ?_ ?_)
  · refine forall₂_congr fun z _ => ⟨fun k => ContMDiffAt.comp z k (proj_holo z), holoAt_of_plane⟩
  · refine forall₂_congr fun z _ => ?_
    rw [ord_plane, mero_plane, o1, o2]

lemma fr : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]

/-- A closed parallelogram has the whole torus as its image. -/
lemma parallelogram {a b : ℂ} (hl : LinearIndependent ℝ ![a, b])
    (hs : Submodule.span ℤ {a, b} = Λ) (c : ℂ) :
    proj Λ '' {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, z = c + s * a + t * b} = univ := by
  let B := basisOfLinearIndependentOfCardEqFinrank hl (by rw [fr, Fintype.card_fin])
  have hB : ⇑B = ![a, b] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨w, rfl⟩ := proj_surj x
  have rep := B.sum_repr (w - c)
  rw [Fin.sum_univ_two, hB] at rep
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at rep
  set s := B.repr (w - c) 0
  set t := B.repr (w - c) 1
  refine ⟨c + (Int.fract s : ℝ) * a + (Int.fract t : ℝ) * b, ⟨Int.fract s, ⟨Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩, Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
  rw [proj_eq, ← hs, Submodule.mem_span_pair]
  refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
  have es : (s : ℂ) = ⌊s⌋ + (Int.fract s : ℝ) := by exact_mod_cast (Int.floor_add_fract s).symm
  have et : (t : ℂ) = ⌊t⌋ + (Int.fract t : ℝ) := by exact_mod_cast (Int.floor_add_fract t).symm
  rw [es, et] at rep
  simp only [zsmul_eq_mul]
  linear_combination rep

/-- A lattice has two generators that are independent over the real numbers. -/
lemma generators (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧ Submodule.span ℤ {a, b} = Λ := by
  have := ZLattice.module_finite ℝ Λ
  have := ZLattice.module_free ℝ Λ
  have r : Module.finrank ℤ Λ = 2 := by rw [ZLattice.rank ℝ Λ, fr]
  let b := Module.finBasisOfFinrankEq ℤ Λ r
  have e : ⇑(b.ofZLatticeBasis ℝ Λ) = ![(b 0 : ℂ), (b 1 : ℂ)] := by
    ext k; fin_cases k <;> simp
  refine ⟨b 0, b 1, e ▸ (b.ofZLatticeBasis ℝ Λ).linearIndependent, ?_⟩
  have := b.ofZLatticeBasis_span ℝ Λ
  rw [e] at this
  simpa [Matrix.range_cons, Set.pair_comm] using this

instance [IsZLattice ℝ Λ] : CompactSpace (Tor Λ) := by
  obtain ⟨a, b, hl, hs⟩ := generators Λ
  refine ⟨?_⟩
  rw [← parallelogram hl hs 0]
  refine IsCompact.image ?_ proj_cont
  have : {z : ℂ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, z = 0 + s * a + t * b} =
      (fun q : ℝ × ℝ => 0 + (q.1 : ℂ) * a + q.2 * b) '' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext z; constructor
    · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact ⟨s, hs, t, ht, rfl⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

end torus

/-- geo.riemann-surfaces.eg-sphere-torus. The claims of the example: the sphere (`sphere` holds the
neighbourhoods, charts, change of coordinates and compactness), meromorphic functions as maps to
the sphere, and the torus with its charts, its compactness and its functions. -/
theorem example_ :
    ((𝓝 (OnePoint.infty : OnePoint ℂ)).HasBasis (fun _ : ℝ => True)
        (fun r => ((↑) '' {z : ℂ | r < ‖z‖}) ∪ {OnePoint.infty}) ∧
      (finChart.source = {OnePoint.infty}ᶜ ∧ finChart.target = univ ∧
        ∀ z : ℂ, finChart (z : OnePoint ℂ) = z) ∧
      (infChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ ∧ infChart.target = univ ∧
        infChart OnePoint.infty = 0 ∧ ∀ z : ℂ, z ≠ 0 → infChart (z : OnePoint ℂ) = 1 / z) ∧
      ((finChart.symm.trans infChart).source = {0}ᶜ ∧
        ∀ z : ℂ, z ≠ 0 → (finChart.symm.trans infChart) z = 1 / z) ∧
      atlas ℂ (OnePoint ℂ) = {finChart, infChart} ∧ IsManifold 𝓘(ℂ) ω (OnePoint ℂ) ∧
      T2Space (OnePoint ℂ) ∧ ConnectedSpace (OnePoint ℂ) ∧ CompactSpace (OnePoint ℂ)) ∧
    (∀ (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
        [ConnectedSpace X],
      (∀ (P : Set X) (f : X → ℂ), glue P f ⁻¹' {OnePoint.infty} = P ∧
        (IsMeromorphic P f ↔ Holo (glue P f) ∧ ∃ x, glue P f x ≠ OnePoint.infty)) ∧
      ∀ F : X → OnePoint ℂ, glue (F ⁻¹' {OnePoint.infty}) (toC ∘ F) = F) ∧
    ∀ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      (∀ D : Set ℂ, IsOpen D → InjOn (proj Λ) D → IsOpen (proj Λ '' D) ∧
        ∃ e ∈ Charts (Tor Λ), e.source = proj Λ '' D ∧ e.target = D ∧ ⇑e.symm = proj Λ) ∧
      (∀ e ∈ Charts (Tor Λ), ∀ e' ∈ Charts (Tor Λ), ⇑e.symm = proj Λ → ⇑e'.symm = proj Λ →
        ∀ z ∈ (e.symm.trans e').source, ∃ l ∈ Λ, ∀ᶠ w in 𝓝 z, (e.symm.trans e') w = w + l) ∧
      (∀ a b : ℂ, LinearIndependent ℝ ![a, b] → Submodule.span ℤ {a, b} = Λ → ∀ c,
        proj Λ '' {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, z = c + s * a + t * b} = univ) ∧
      (IsManifold 𝓘(ℂ) ω (Tor Λ) ∧ T2Space (Tor Λ) ∧ ConnectedSpace (Tor Λ) ∧
        CompactSpace (Tor Λ)) ∧
      (∀ P h, IsMeromorphic P h ↔ IsMeromorphic (proj Λ ⁻¹' P) (h ∘ proj Λ)) ∧
      ∀ g : ℂ → ℂ, (∀ z, ∀ l ∈ Λ, g (z + l) = g z) → ∃! h : Tor Λ → ℂ, h ∘ proj Λ = g := by
  refine ⟨sphere, fun X _ _ _ _ _ => ⟨fun P f => ⟨glue_infty P f, meromorphic_iff P f⟩, glue_toC⟩,
    fun Λ _ _ => ⟨fun D o i => ⟨proj_open D o, discChart D o i, discChart_mem, rfl, rfl, rfl⟩,
      fun e _ e' _ hs hs' z hz => ?_, fun a b hl hs => parallelogram hl hs,
      ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, elliptic, fun g hg => ?_⟩⟩
  · exact change_translation hs hs' hz
  · refine ⟨fun x => g (surjInv proj_surj x), ?_, fun h hh => ?_⟩
    · ext z
      have := proj_eq.mp (surjInv_eq (proj_surj (Λ := Λ)) (proj Λ z)).symm
      simpa using hg z _ this
    · ext x
      simp only [← hh, comp_apply, surjInv_eq (proj_surj (Λ := Λ))]

end Arche.Lessons.RiemannSurfaces.EgSphereTorus
