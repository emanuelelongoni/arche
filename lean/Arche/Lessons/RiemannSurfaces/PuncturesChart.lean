import Arche.Lessons.RiemannSurfaces.Shared
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Charts for which a given map is a power, used in `geo.riemann-surfaces.punctures.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.PuncturesChart
noncomputable section
open Set Topology Filter Metric Arche.Lessons.RiemannSurfaces.Shared
open scoped Manifold ContDiff

/-- A continuous solution `τ` of `g (τ u) = h u` is analytic where `g'` is not zero. -/
lemma root_analytic {g τ : ℂ → ℂ} {z : ℂ} (c : ContinuousAt τ z) (hg : AnalyticAt ℂ g (τ z))
    (hd : deriv g (τ z) ≠ 0) (h : AnalyticAt ℂ (fun u => g (τ u)) z) : AnalyticAt ℂ τ z := by
  have hs := hg.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let R := hs.toOpenPartialHomeomorph g
  have hR : ⇑R = g := hs.toOpenPartialHomeomorph_coe
  have mR : τ z ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have a : ContDiffAt ℂ ω R.symm (g (τ z)) := by
    have l : R.symm (g (τ z)) = τ z := by rw [← hR, R.left_inv mR]
    refine R.contDiffAt_symm_deriv (f₀' := deriv g (τ z)) hd ?_ ?_ ?_
    · rw [← hR]; exact R.map_source mR
    · rw [hR, l]; exact hg.differentiableAt.hasDerivAt
    · rw [hR, l]; exact hg.contDiffAt
  have b : AnalyticAt ℂ (fun u => R.symm (g (τ u))) z :=
    AnalyticAt.comp (g := R.symm) a.analyticAt h
  refine b.congr ?_
  filter_upwards [c (R.open_source.mem_nhds mR)] with u hu
  rw [← hR]; exact R.left_inv hu

/-- The same if `g'` may vanish at the one point `τ z`: a continuous function that is
analytic outside a point is analytic. -/
lemma root_analytic' {g τ : ℂ → ℂ} {z : ℂ} (c : ∀ᶠ u in 𝓝 z, ContinuousAt τ u)
    (hg : AnalyticAt ℂ g (τ z)) (hd : ∀ᶠ w in 𝓝[≠] (τ z), deriv g w ≠ 0)
    (h : AnalyticAt ℂ (fun u => g (τ u)) z) (ne : ∀ᶠ u in 𝓝[≠] z, τ u ≠ τ z) :
    AnalyticAt ℂ τ z := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ c.self_of_nhds
  have t : Tendsto τ (𝓝[≠] z) (𝓝[≠] (τ z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨c.self_of_nhds.mono_left nhdsWithin_le_nhds, ne⟩
  filter_upwards [c.filter_mono nhdsWithin_le_nhds, t.eventually hd,
    (t.mono_right nhdsWithin_le_nhds).eventually hg.eventually_analyticAt,
    h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with u h1 h2 h3 h4
  exact (root_analytic h1 h3 h2 h4).differentiableAt

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- `ψ` is a chart at `x` and `c` one at `f x`, and in them `f` is `z ↦ z ^ n`. -/
structure Pow (f : X → Y) (x : X) (n : ℕ) (ψ : OpenPartialHomeomorph X ℂ)
    (c : OpenPartialHomeomorph Y ℂ) : Prop where
  pos : n ≠ 0
  chart : c ∈ Charts Y
  mem : x ∈ ψ.source
  zero : ψ x = 0
  maps : ∀ y ∈ ψ.source, f y ∈ c.source
  eq : ∀ y ∈ ψ.source, c (f y) = ψ y ^ n

lemma Pow.zero' {f : X → Y} {x n ψ c} (h : Pow f x n ψ c) : c (f x) = 0 := by
  rw [h.eq x h.mem, h.zero, zero_pow h.pos]

lemma near {e : OpenPartialHomeomorph X ℂ} {p : X} (hp : p ∈ e.source) {V : Set X}
    (h : V ∈ 𝓝 p) : ∀ᶠ z in 𝓝 (e p), e.symm z ∈ V := by
  have := e.symm.continuousAt (e.map_source hp)
  rw [ContinuousAt, e.left_inv hp] at this
  exact this h

variable [IsManifold 𝓘(ℂ) ω Y]

/-- The change between two such charts is analytic. -/
lemma Pow.change {f : X → Y} {x x' n n' ψ ψ' c c'} (h : Pow f x n ψ c) (h' : Pow f x' n' ψ' c')
    {y : X} (hy : y ∈ ψ.source) (hy' : y ∈ ψ'.source) :
    AnalyticAt ℂ (fun z => ψ' (ψ.symm z)) (ψ y) := by
  have near := near hy (ψ'.open_source.mem_nhds hy')
  have tg := ψ.open_target.mem_nhds (ψ.map_source hy)
  refine root_analytic' (g := fun w => w ^ n') ?_ (analyticAt_id.pow n') ?_ ?_ ?_
  · filter_upwards [near, tg] with z hz ht
    exact (ψ'.continuousAt hz).comp (ψ.symm.continuousAt ht)
  · by_cases w0 : ψ' (ψ.symm (ψ y)) = 0
    · rw [w0]
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      simp [h'.pos, hw']
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds w0)] with w hw
      have hw' : w ≠ 0 := hw
      simp [h'.pos, hw']
  · have a : AnalyticAt ℂ (fun z => c' (c.symm (z ^ n))) (ψ y) := by
      have := change_analytic h.chart h'.chart (h.maps y hy) (h'.maps y hy')
      rw [h.eq y hy] at this
      exact AnalyticAt.comp (g := fun z => c' (c.symm z)) this (analyticAt_id.pow n)
    refine a.congr ?_
    filter_upwards [near, tg] with z hz ht
    have m := ψ.map_target ht
    have e := h.eq _ m
    rw [ψ.right_inv ht] at e
    simp only [← h'.eq _ hz, ← e, c.left_inv (h.maps _ m)]
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [near, tg] with z hz ht hn e
    rw [ψ.left_inv hy] at e
    exact hn (by rw [mem_singleton_iff, ← ψ'.injOn hz hy' e, ψ.right_inv ht])

/-- A map that looks everywhere like a power gives its source the structure of a Riemann
surface for which it is holomorphic. -/
theorem exists_structure (f : X → Y) (h : ∀ x, ∃ n ψ c, Pow f x n ψ c) (hf : Continuous f) :
    ∃ (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X), Holo f ∧
      ∀ x n ψ c, Pow f x n ψ c → ψ ∈ Charts X ∧ ram f x = n := by
  choose n ψ c hp using h
  let C : ChartedSpace ℂ X :=
    { atlas := {ψ | ∃ x n c, Pow f x n ψ c}
      chartAt := ψ
      mem_chart_source := fun x => (hp x).mem
      chart_mem_atlas := fun x => ⟨x, _, _, hp x⟩ }
  have M : IsManifold 𝓘(ℂ) ω X := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro e e' ⟨x, n, c, h⟩ ⟨x', n', c', h'⟩ z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, id,
      range_id, inter_univ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hz
    have := (h.change h' (e.map_target hz.1) hz.2).contDiffAt (n := ω)
    rw [e.right_inv hz.1] at this
    exact this.contDiffWithinAt
  have key x n ψ c (h : Pow f x n ψ c) : ψ ∈ Charts X :=
    IsManifold.subset_maximalAtlas ⟨x, n, c, h⟩
  have holo : Holo f := by
    intro x
    refine (holoAt_iff (key _ _ _ _ (hp x)) (hp x).chart (hp x).mem ((hp x).maps x (hp x).mem)).mpr
      ⟨hf.continuousAt, (analyticAt_id.pow (n x)).congr ?_⟩
    filter_upwards [(ψ x).open_target.mem_nhds ((ψ x).map_source (hp x).mem)] with z hz
    simp only [inCharts, (hp x).eq _ ((ψ x).map_target hz), (ψ x).right_inv hz, Pi.pow_apply, id]
  refine ⟨C, M, holo, fun x n ψ c h => ⟨key _ _ _ _ h, ?_⟩⟩
  refine ram_of_pow (holo x) (key _ _ _ _ h) h.chart h.mem (h.maps x h.mem) h.zero h.zero' ?_
  filter_upwards [ψ.open_source.mem_nhds h.mem] with y hy using h.eq y hy

/-- A continuous map into a Riemann surface is holomorphic if it becomes a nonconstant
holomorphic map after a holomorphic map. -/
theorem holo_of_comp {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {φ : X → Z} {f : Z → Y} (hφ : Continuous φ)
    (hf : Holo f) (hc : Holo (f ∘ φ)) (ne : ∀ p, ∀ᶠ x in 𝓝[≠] p, f (φ x) ≠ f (φ p)) :
    Holo φ := by
  intro p
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hZ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (φ p)
  have hY := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (f (φ p))
  have sX := mem_chart_source ℂ p
  have sZ := mem_chart_source ℂ (φ p)
  have sY := mem_chart_source ℂ (f (φ p))
  refine (holoAt_iff hX hZ sX sZ).mpr ⟨hφ.continuousAt, ?_⟩
  let e := chartAt ℂ p
  let u := chartAt ℂ (φ p)
  let c := chartAt ℂ (f (φ p))
  have at0 : inCharts e u φ (e p) = u (φ p) := by simp [inCharts, e]
  have ag := HoloAt.analytic (hf (φ p)) hZ hY sZ sY
  have ac := HoloAt.analytic (hc p) hX hY sX sY
  have n1 := near_chart sX (hφ.continuousAt (u.open_source.mem_nhds sZ))
  have n2 := near_chart sX ((hf.continuous.comp hφ).continuousAt (c.open_source.mem_nhds sY))
  have tg := e.open_target.mem_nhds (e.map_source sX)
  have eqc : (fun z => inCharts u c f (inCharts e u φ z)) =ᶠ[𝓝 (e p)] inCharts e c (f ∘ φ) := by
    filter_upwards [n1] with z hz
    have hz' : φ (e.symm z) ∈ u.source := hz
    simp [inCharts, u.left_inv hz']
  have cont : ∀ᶠ z in 𝓝 (e p), ContinuousAt (inCharts e u φ) z := by
    filter_upwards [n1, tg] with z hz ht
    exact ContinuousAt.comp (g := u) (f := fun z => φ (e.symm z)) (u.continuousAt hz)
      (ContinuousAt.comp (g := φ) hφ.continuousAt (e.symm.continuousAt ht))
  have sep : ∀ᶠ z in 𝓝[≠] (e p), inCharts u c f (inCharts e u φ z) ≠ c (f (φ p)) := by
    filter_upwards [near_chart_ne sX (ne p), n1.filter_mono nhdsWithin_le_nhds,
      n2.filter_mono nhdsWithin_le_nhds] with z hz h1 h2 e0
    have h1' : φ (e.symm z) ∈ u.source := h1
    simp only [inCharts, u.left_inv h1'] at e0
    exact hz (c.injOn h2 sY e0)
  have atq : inCharts u c f (inCharts e u φ (e p)) = c (f (φ p)) := by
    rw [at0]; simp [inCharts, u]
  refine root_analytic' (g := inCharts u c f) cont (by rw [at0]; exact ag) ?_
    (ac.congr eqc.symm) ?_
  · rw [at0]
    rcases ag.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (h.and ag.eventually_analyticAt)
      have cst : ∀ w ∈ ball (u (φ p)) ε, inCharts u c f w = inCharts u c f (u (φ p)) := by
        intro w hw
        refine (convex_ball _ _).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
          (fun w hw => (hb w hw).2.differentiableAt.differentiableWithinAt) ?_ hw
          (mem_ball_self hε)
        intro w hw
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        ext
        simpa using (hb w hw).1
      have ev : ∀ᶠ z in 𝓝[≠] (e p), False := by
        have k := cont.self_of_nhds
        rw [ContinuousAt, at0] at k
        filter_upwards [sep, mem_nhdsWithin_of_mem_nhds (k (ball_mem_nhds _ hε))] with z h1 h2
        exact h1 (by rw [cst (inCharts e u φ z) h2, ← at0, atq])
      exact (inferInstance : (𝓝[≠] (e p)).NeBot).ne (by simpa using ev)
    · exact h
  · filter_upwards [sep] with z hz e0
    exact hz (by rw [e0, atq])

/-- An isomorphism has the ramification index `1`. -/
lemma ram_iso {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (φ : X ≃ₜ Z) (h : Holo φ) (h' : Holo φ.symm) (x : X) :
    ram φ x = 1 := by
  have := ram_comp (g := φ.symm) (f := φ) (p := x) (h' _) (h _)
  rw [φ.symm_comp_self] at this
  have one : ram (id : X → X) x = 1 := by
    obtain ⟨c, hc, m, c0⟩ := centred x
    exact ram_of_pow contMDiffAt_id hc hc m m c0 c0 (.of_forall fun y => by simp)
  rw [one] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

/-- Around a point there is a chart onto the unit disc, inside a given neighbourhood. -/
lemma unit_chart (q : Y) {V : Set Y} (hV : V ∈ 𝓝 q) : ∃ c ∈ Charts Y, q ∈ c.source ∧ c q = 0 ∧
    c.target = ball 0 1 ∧ c.source ⊆ V := by
  obtain ⟨u, hu, mu, u0⟩ := centred q
  obtain ⟨r, hr, h⟩ := sub_chart hu mu analyticAt_id (by simp) hV
  obtain ⟨v, hv, mv, sv, ev, tv⟩ := h r hr le_rfl
  have v0 : v q = 0 := by rw [ev q mv, id, u0]
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero r0)
  refine ⟨v.trans m.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Charts, IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hv ⊢
    constructor
    · have : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω m := (contDiff_const.mul contDiff_id).contMDiff
      exact (this.comp_contMDiffOn hv.1).mono (by simp)
    · have : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω m.symm := by
        have : ⇑m.symm = fun z => ((r : ℂ)⁻¹)⁻¹ * z := rfl
        rw [this]
        exact (contDiff_const.mul contDiff_id).contMDiff
      exact hv.2.comp this.contMDiffOn (by intro z hz; simpa using hz)
  · simpa using mv
  · simp [v0, m]
  · ext z
    rw [u0] at tv
    simp [tv, m, abs_of_pos hr, mul_lt_iff_lt_one_right hr]
  · intro x hx
    exact (sv (by simpa using hx)).2

end
end Arche.Lessons.RiemannSurfaces.PuncturesChart
