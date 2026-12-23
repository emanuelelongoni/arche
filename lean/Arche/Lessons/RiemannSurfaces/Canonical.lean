import Arche.Lessons.RiemannSurfaces.Residues
import Arche.Lessons.RiemannSurfaces.EgSphereTorus
import Arche.Lessons.RiemannSurfaces.Degree

/-!
The degree of a nonzero meromorphic one-form on a compact Riemann surface: it is the same for all
forms, it is `-2` on the sphere and `0` on a torus, and a pull-back changes it by the ramification.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Canonical
open Shared Functions Forms Residues Degree EgSphereTorus
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {e e₁ : OpenPartialHomeomorph X ℂ} {v w : Form X} {p : X}

/-- The form is meromorphic and not `0`: somewhere it does not vanish identically near the point. -/
def Nonzero (w : Form X) : Prop := MeroForm w ∧ ∃ p, ford w p ≠ ⊤

/-- The degree: the sum of the orders. -/
def deg (w : Form X) : ℤ := ∑ᶠ p, (ford w p).untop₀

lemma ford_near (hw : MeroForm w) (hn : ford w p ≠ ⊤) : ∀ᶠ x in 𝓝[≠] p, ford w x = 0 := by
  have hp := mem_chart_source ℂ p
  have a := (hw p).eventually_analyticAt
  have b := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hw p)).mp hn
  refine of_near_chart_ne hp ?_
  filter_upwards [a, b, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hp))] with z ha hb ht
  rw [ford_eq w (IsManifold.chart_mem_maximalAtlas p) ((chartAt ℂ p).map_target ht),
    (chartAt ℂ p).right_inv ht, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hb]
  rfl

lemma ford_near_top (h : ford w p = ⊤) : ∀ᶠ x in 𝓝[≠] p, ford w x = ⊤ := by
  have hp := mem_chart_source ℂ p
  refine of_near_chart_ne hp ?_
  filter_upwards [eventually_eventually_nhdsWithin.mpr (meromorphicOrderAt_eq_top_iff.mp h),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hp))] with z h1 h2 ht
  rw [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
  rw [ford_eq w (IsManifold.chart_mem_maximalAtlas p) ((chartAt ℂ p).map_target ht),
    (chartAt ℂ p).right_inv ht]
  exact meromorphicOrderAt_eq_top_iff.mpr (h1.filter_mono nhdsWithin_le_nhds)

/-- On a connected surface a form that is not `0` has a finite order everywhere. -/
lemma Nonzero.ne_top [PreconnectedSpace X] (hw : Nonzero w) (p : X) : ford w p ≠ ⊤ := by
  obtain ⟨hm, q, hq⟩ := hw
  let S := {x | ford w x = ⊤}
  have whole {x : X} {P : X → Prop} (hx : P x) (hy : ∀ᶠ y in 𝓝[≠] x, P y) : ∀ᶠ y in 𝓝 x, P y := by
    filter_upwards [eventually_nhdsWithin_iff.mp hy] with y k
    by_cases e : y = x
    · exact e ▸ hx
    · exact k e
  have o : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    whole (P := fun y => y ∈ S) hx (ford_near_top hx)
  have cl : IsClosed S := by
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
    refine whole (P := fun y => y ∈ Sᶜ) hx ?_
    filter_upwards [ford_near hm hx] with y hy ht
    exact WithTop.zero_ne_top (hy.symm.trans ht)
  intro hp
  have := IsClopen.eq_univ ⟨cl, o⟩ ⟨p, hp⟩
  exact hq (show q ∈ S from this ▸ mem_univ q)

lemma Nonzero.finite [ConnectedSpace X] [CompactSpace X] (hw : Nonzero w) :
    {p | ford w p ≠ 0}.Finite := finite_of_near fun p => by
  filter_upwards [ford_near hw.1 (hw.ne_top p)] with x hx
  exact not_not.mpr hx

lemma Nonzero.support [ConnectedSpace X] [CompactSpace X] (hw : Nonzero w) :
    (support fun p => (ford w p).untop₀).Finite :=
  hw.finite.subset fun p hp h => hp (by simp [h])

/-! ### Step 1 -/

/-- The factor `f` with `v = f w`. -/
def quot (v w : Form X) (x : X) : ℂ :=
  coef v (chartAt ℂ x) (chartAt ℂ x x) / coef w (chartAt ℂ x) (chartAt ℂ x x)

lemma quot_chart (v w : Form X) (he : e ∈ Charts X) {z : ℂ} (hz : z ∈ e.target) :
    quot v w (e.symm z) = coef v e z * (coef w e z)⁻¹ := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (e.symm z)
  have hs := mem_chart_source ℂ (e.symm z)
  have h0 := change_deriv he hX (e.map_target hz) hs
  rw [e.right_inv hz] at h0
  rw [quot, coef_change v he hX hz hs, coef_change w he hX hz hs, ← div_eq_mul_inv,
    mul_div_mul_right _ _ h0]

lemma mero_quot (hv : MeroForm v) (hw : MeroForm w) : Mero (quot v w) := fun p => by
  refine MeromorphicAt.congr ((hv p).mul (hw p).inv) (Filter.Eventually.filter_mono
    nhdsWithin_le_nhds ?_)
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
  exact (quot_chart v w (IsManifold.chart_mem_maximalAtlas p) hz).symm

lemma ord_quot (hv : MeroForm v) (hw : MeroForm w) (p : X) :
    ord (quot v w) p = ford v p + -ford w p := by
  have : ord (quot v w) p = meromorphicOrderAt
      (coef v (chartAt ℂ p) * (coef w (chartAt ℂ p))⁻¹) (chartAt ℂ p p) := by
    refine meromorphicOrderAt_congr (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    exact quot_chart v w (IsManifold.chart_mem_maximalAtlas p) hz
  rw [this, meromorphicOrderAt_mul (hv p) (hw p).inv, meromorphicOrderAt_inv]
  rfl

/-- Two forms that are not `0` have the same degree. -/
theorem stepOne [T2Space X] [ConnectedSpace X] [CompactSpace X] (hv : Nonzero v) (hw : Nonzero w) :
    deg v = deg w := by
  have o (p : X) : (ord (quot v w) p).untop₀ = (ford v p).untop₀ - (ford w p).untop₀ := by
    rw [ord_quot hv.1 hw.1]
    lift ford v p to ℤ using hv.ne_top p with a
    lift ford w p to ℤ using hw.ne_top p with b
    rfl
  have nt : ord (quot v w) (Classical.arbitrary X) ≠ ⊤ := by
    rw [ord_quot hv.1 hw.1]
    lift ford v (Classical.arbitrary X) to ℤ using hv.ne_top _ with a
    lift ford w (Classical.arbitrary X) to ℤ using hw.ne_top _ with b
    exact WithTop.coe_ne_top
  have h := (sum_ord (mero_quot hv.1 hw.1) nt).2
  rw [finsum_congr o, finsum_sub_distrib hv.support hw.support, sub_eq_zero] at h
  exact h

/-! ### Step 2 -/

/-- The form `dz` on the sphere. -/
def dzSphere : Form (OnePoint ℂ) := diff toC

lemma holo_toC (z : ℂ) : HoloAt toC (z : OnePoint ℂ) :=
  zeroPart (F := id) contMDiffAt_id (OnePoint.coe_ne_infty z)

lemma ford_sphere (z : ℂ) : ford dzSphere (z : OnePoint ℂ) = 0 := by
  rw [ford_eq dzSphere finChart_mem (by simp)]
  have : coef dzSphere finChart = fun _ => 1 := by
    funext u
    rw [dzSphere, coef_diff finChart_mem (by simp) (by simpa using holo_toC u)]
    simp
  rw [this, analyticAt_const.meromorphicOrderAt_eq,
    analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero]
  rfl

lemma ford_infty : ford dzSphere OnePoint.infty = (-2 : ℤ) := by
  rw [ford_eq dzSphere infChart_mem (by simp), infChart_infty]
  have : coef dzSphere infChart =ᶠ[𝓝[≠] 0] fun u => (u - 0) ^ (-2 : ℤ) • (-1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u ≠ 0 := hu
    have hs : infChart.symm u = ((u⁻¹ : ℂ) : OnePoint ℂ) := by simp [flip_coe hu]
    rw [dzSphere, coef_diff infChart_mem (by simp) (by rw [hs]; exact holo_toC _)]
    have : (fun z => toC (infChart.symm z)) =ᶠ[𝓝 u] fun z => z⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hu] with y hy
      have : infChart.symm y = ((y⁻¹ : ℂ) : OnePoint ℂ) := by simp [flip_coe hy]
      rw [this]; rfl
    rw [this.deriv_eq, deriv_inv]
    simp [zpow_neg]
  have m : MeromorphicAt (fun u : ℂ => (u - 0) ^ (-2 : ℤ) • (-1 : ℂ)) 0 := by fun_prop
  rw [meromorphicOrderAt_congr this, meromorphicOrderAt_eq_int_iff m]
  exact ⟨fun _ => -1, analyticAt_const, by simp, .of_forall fun _ => rfl⟩

lemma sphere : Nonzero dzSphere ∧ deg dzSphere = -2 := by
  refine ⟨⟨mero_diff (mero_toC (F := id) contMDiff_id), ((0 : ℂ) : OnePoint ℂ), ?_⟩, ?_⟩
  · rw [ford_sphere]; exact WithTop.zero_ne_top
  · rw [deg, finsum_eq_single _ OnePoint.infty, ford_infty]
    · rfl
    · intro x hx
      induction x using OnePoint.rec with
      | infty => exact absurd rfl hx
      | coe z => rw [ford_sphere]; rfl

section torus
variable {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]

/-- The form `dz` on a torus. Its value at `x` is the derivative of any chart at `x`. -/
def dzTorus (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] : Form (Tor Λ) :=
  fun x => diff (chartAt ℂ x) x

lemma coef_family (F : X → X → ℂ) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    coef (fun x => diff (F x) x) e z = coef (diff (F (e.symm z))) e z := rfl

lemma chart_symm (x : Tor Λ) : ⇑(chartAt ℂ x).symm = proj Λ := rfl

/-- In each chart that is an inverse of the projection it is `1 dz`, because the changes of
coordinates are translations. -/
lemma coef_torus {e : OpenPartialHomeomorph (Tor Λ) ℂ} (he : e ∈ Charts (Tor Λ))
    (es : ⇑e.symm = proj Λ) {z : ℂ} (hz : z ∈ e.target) : coef (dzTorus Λ) e z = 1 := by
  have h1 := coef_family (fun x : Tor Λ => chartAt ℂ x) e z
  have cs := chart_symm (e.symm z)
  have hs : e.symm z ∈ (chartAt ℂ (e.symm z)).source := mem_chart_source ℂ _
  have cX : chartAt ℂ (e.symm z) ∈ Charts (Tor Λ) := IsManifold.chart_mem_maximalAtlas _
  generalize chartAt ℂ (e.symm z) = c at h1 cs hs cX
  refine h1.trans ?_
  rw [coef_diff he hz (contMDiffAt_of_mem_maximalAtlas cX hs)]
  rw [es] at hs
  obtain ⟨l, -, hl⟩ := proj_chart cs hs
  have h2 : (fun w => c (e.symm w)) =ᶠ[𝓝 z] fun w => w + l := by
    rw [es]; exact hl
  rw [h2.deriv_eq]
  simp

lemma ford_torus (x : Tor Λ) : MeromorphicAt (coef (dzTorus Λ) (chartAt ℂ x)) (chartAt ℂ x x) ∧
    ford (dzTorus Λ) x = 0 := by
  have : coef (dzTorus Λ) (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)] fun _ => 1 := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
    exact coef_torus (IsManifold.chart_mem_maximalAtlas _) (chart_symm x) hz
  have a : AnalyticAt ℂ (coef (dzTorus Λ) (chartAt ℂ x)) (chartAt ℂ x x) :=
    analyticAt_const.congr this.symm
  refine ⟨a.meromorphicAt, ?_⟩
  rw [ford, a.meromorphicOrderAt_eq, a.analyticOrderAt_eq_zero.mpr (by simp [this.self_of_nhds])]
  rfl

lemma torus : Nonzero (dzTorus Λ) ∧ deg (dzTorus Λ) = 0 := by
  refine ⟨⟨fun x => (ford_torus x).1, proj Λ 0, by simp [(ford_torus _).2]⟩, ?_⟩
  rw [deg, finsum_congr (g := fun _ => 0) fun x => by rw [(ford_torus x).2]; rfl, finsum_zero]

end torus

/-! ### Step 3 -/

/-- The order of the pull-back is `e m + (e - 1)`. -/
lemma ford_pull [T2Space X] [T2Space Y] [ConnectedSpace X] [ConnectedSpace Y] {f : X → Y} (hf : Holo f)
    (hn : ¬ ∃ q, ∀ x, f x = q) {w : Form Y} (hw : MeroForm w) (p : X) {m : ℤ}
    (hm : ford w (f p) = m) :
    MeromorphicAt (coef (pull f w) (chartAt ℂ p)) (chartAt ℂ p p) ∧
      ford (pull f w) p = ((ram f p * m + (ram f p - 1) : ℤ) : WithTop ℤ) := by
  have rp := ram_pos hf hn p
  obtain ⟨u, c, hu, hc, pu, pc, u0, c0, k⟩ := (degree hf hn).1.2.1 p
  set n := ram f p
  have hwc := (mero_iff w hc pc).mp (hw (f p))
  have hm : meromorphicOrderAt (coef w c) 0 = m := by rw [← hm, ford_eq w hc pc, c0]
  rw [c0] at hwc
  obtain ⟨g, ag, g0, hg⟩ := (meromorphicOrderAt_eq_int_iff hwc).mp hm
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ u.target := by
    have := u.open_target.mem_nhds (u.map_source pu); rwa [u0] at this
  have ψ {z : ℂ} (hz : z ∈ u.target) : inCharts u c f z = z ^ n := by
    simp only [inCharts, (k _ (u.map_target hz)).2, u.right_inv hz]
  have ten : Tendsto (fun z : ℂ => z ^ n) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun z : ℂ => z ^ n) 0 := by fun_prop
      have h := this.tendsto
      simp only [zero_pow rp.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_ne_zero n hz
  have key : coef (pull f w) u =ᶠ[𝓝[≠] 0] fun z => (z - 0) ^ (n * m + (n - 1) : ℤ) •
      ((n : ℂ) * g (z ^ n)) := by
    filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds ev.eventually_nhds,
      ten.eventually hg, self_mem_nhdsWithin] with z h1 h2 h3 h4
    have h4 : z ≠ 0 := h4
    have d : deriv (inCharts u c f) z = n * z ^ (n - 1) := by
      rw [EventuallyEq.deriv_eq (h2.mono fun y hy => ψ hy)]; simp
    rw [coef_pull hu hc h1 (hf _) (k _ (u.map_target h1)).1, d, ψ h1, h3, sub_zero, sub_zero,
      zpow_add₀ h4, zpow_mul, zpow_natCast,
      show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    simp only [smul_eq_mul]
    ring
  have aG : AnalyticAt ℂ (fun z : ℂ => (n : ℂ) * g (z ^ n)) 0 := by
    refine analyticAt_const.mul (AnalyticAt.comp (g := g) (f := fun z : ℂ => z ^ n) ?_
      (analyticAt_id.pow n))
    simpa only [zero_pow rp.ne'] using ag
  have mm : MeromorphicAt (coef (pull f w) u) (u p) := by
    rw [u0]
    refine MeromorphicAt.congr ?_ key.symm
    exact (((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow _).smul aG.meromorphicAt
  refine ⟨(mero_iff _ hu pu).mpr mm, ?_⟩
  rw [ford_eq _ hu pu]
  refine (meromorphicOrderAt_eq_int_iff mm).mpr ?_
  rw [u0]
  refine ⟨_, aG, ?_, key⟩
  simp only [zero_pow rp.ne']
  exact mul_ne_zero (Nat.cast_ne_zero.mpr rp.ne') g0

/-- A map of degree `d ≥ 1` is not constant. -/
lemma not_constant [T2Space X] [Nonempty X] {f : X → Y} {d : ℕ}
    (hd : IsDegree f d) : ¬ ∃ q, ∀ x, f x = q := by
  rintro ⟨q, hq⟩
  have h : f ⁻¹' {q} = univ := eq_univ_of_forall hq
  have fin : (univ : Set X).Finite := h ▸ (hd q).1
  obtain ⟨p⟩ := ‹Nonempty X›
  have o : ({p}ᶜ : Set X)ᶜ ∈ 𝓝 p :=
    ((fin.subset (subset_univ _)).isClosed (s := ({p}ᶜ : Set X))).isOpen_compl.mem_nhds (by simp)
  have := punctured p
  exact (Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin : ({p}ᶜ : Set X) ∈ 𝓝[≠] p)
    (mem_nhdsWithin_of_mem_nhds o))).elim fun x hx => hx.2 hx.1

/-- Part (c). -/
theorem stepThree [T2Space X] [ConnectedSpace X] [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    [CompactSpace Y] {f : X → Y} (hf : Holo f) {d : ℕ} (hd : IsDegree f d) {w : Form Y}
    (hw : Nonzero w) : Nonzero (pull f w) ∧ {p | ram f p ≠ 1}.Finite ∧
      deg (pull f w) = d * deg w + ∑ᶠ p, ((ram f p : ℤ) - 1) := by
  classical
  have hn := not_constant hd
  have nt := hw.ne_top
  have hm (p : X) := ford_pull hf hn hw.1 p (WithTop.coe_untop₀_of_ne_top (nt (f p))).symm
  have fin : {p | ram f p ≠ 1}.Finite := finite_of_near fun p => by
    filter_upwards [ram_near hf (ram_pos hf hn p).ne'] with x hx
    exact not_not.mpr hx
  refine ⟨⟨fun p => (hm p).1, Classical.arbitrary X, by
    rw [(hm _).2]; exact WithTop.coe_ne_top⟩, fin, ?_⟩
  let μ := fun q : Y => (ford w q).untop₀
  let T := hw.support.toFinset
  have pre : (f ⁻¹' (T : Set Y)).Finite := by
    have : f ⁻¹' (T : Set Y) = ⋃ q ∈ T, f ⁻¹' {q} := by ext; simp
    rw [this]; exact T.finite_toSet.biUnion fun q _ => (hd q).1
  let P := pre.toFinset
  have s1 : (support fun p => (ram f p : ℤ) * μ (f p)) ⊆ P := fun p hp => by
    simp only [P, T, Finite.coe_toFinset, mem_preimage, mem_support]
    exact fun h => hp (by simp only [μ, h, mul_zero])
  have s2 : (support fun p => (ram f p : ℤ) - 1).Finite := fin.subset fun p hp h => hp (by simp [h])
  have e : deg (pull f w) = ∑ᶠ p, ((ram f p : ℤ) * μ (f p) + ((ram f p : ℤ) - 1)) :=
    finsum_congr fun p => by rw [(hm p).2]; rfl
  rw [e, finsum_add_distrib (P.finite_toSet.subset s1) s2, finsum_eq_sum_of_support_subset _ s1]
  congr 1
  have mt : ∀ p ∈ P, f p ∈ T := fun p hp => by simpa [P] using hp
  rw [← Finset.sum_fiberwise_of_maps_to mt, deg,
    finsum_eq_sum_of_support_subset (s := T) _ (by simp [T]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have : ∑ p ∈ P with f p = q, ram f p = d := by
    rw [← (hd q).2, finsum_mem_eq_finite_toFinset_sum _ (hd q).1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff, P]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hq, h⟩⟩
  rw [← this]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.mp hp).2]

/-- Atom `geo.riemann-surfaces.canonical.proof`. (a) All nonzero meromorphic one-forms on a compact
Riemann surface have the same degree. (b) There are nonzero forms on the sphere and on a torus, and
the degrees are `-2` and `0`. (c) If `f : X → Y` has the degree `d` and `Y` has a nonzero form, then
`X` has one, and `k(X) = d k(Y) + ∑ (e_p - 1)`. -/
theorem canonical :
    (∀ (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (v w : Form X), Nonzero v → Nonzero w →
        {p | ford v p ≠ 0}.Finite ∧ deg v = deg w) ∧
    ((∃ w : Form (OnePoint ℂ), Nonzero w) ∧ ∀ w : Form (OnePoint ℂ), Nonzero w → deg w = -2) ∧
    (∀ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      (∃ w : Form (Tor Λ), Nonzero w) ∧ ∀ w : Form (Tor Λ), Nonzero w → deg w = 0) ∧
    ∀ (X Y : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] (f : X → Y) (d : ℕ), Holo f →
      1 ≤ d → IsDegree f d → (∃ w : Form Y, Nonzero w) →
        (∃ v : Form X, Nonzero v) ∧ {p | ram f p ≠ 1}.Finite ∧
        ∀ (v : Form X) (w : Form Y), Nonzero v → Nonzero w →
          deg v = d * deg w + ∑ᶠ p, ((ram f p : ℤ) - 1) := by
  refine ⟨?_, ⟨⟨_, sphere.1⟩, fun w hw => (stepOne hw sphere.1).trans sphere.2⟩, ?_, ?_⟩
  · intro X _ _ _ _ _ _ v w hv hw
    exact ⟨hv.finite, stepOne hv hw⟩
  · intro Λ _ _
    exact ⟨⟨_, torus.1⟩, fun w hw => (stepOne hw torus.1).trans torus.2⟩
  · rintro X Y _ _ _ _ _ _ _ _ _ _ _ _ f d hf - hd ⟨w₀, h₀⟩
    have k := stepThree hf hd h₀
    refine ⟨⟨_, k.1⟩, k.2.1, fun v w hv hw => ?_⟩
    have k := stepThree hf hd hw
    rw [stepOne hv k.1, k.2.2]

end Arche.Lessons.RiemannSurfaces.Canonical
