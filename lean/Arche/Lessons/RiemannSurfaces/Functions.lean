import Arche.Lessons.RiemannSurfaces.Shared
import Mathlib.Analysis.Meromorphic.Order

/-!
Meromorphic functions on a Riemann surface. They are written in two ways: as a holomorphic map to
the sphere that is not constantly `∞`, and as a function `h : X → ℂ` that is meromorphic in the
charts, whose values at the isolated exceptional points do not matter. If `F` is a map to the
sphere, `toC ∘ F` is the function; it has the value `0` at the poles.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Functions
open Shared
set_option linter.unusedSectionVars false

/-- The finite value of a point of the sphere, and `0` at `∞`. -/
def toC (x : OnePoint ℂ) : ℂ := x.elim 0 id

@[simp] lemma toC_coe (z : ℂ) : toC (z : OnePoint ℂ) = z := rfl
@[simp] lemma toC_infty : toC OnePoint.infty = 0 := rfl

lemma coe_toC {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) : (toC x : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

lemma finChart_eq {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) : finChart x = toC x := by
  rw [← coe_toC h, finChart_coe, toC_coe]

lemma infChart_eq {x : OnePoint ℂ} (h : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    infChart x = (toC x)⁻¹ := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => rw [infChart_coe (fun e => h (by rw [e])), toC_coe]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {h k : X → ℂ} {p : X} {e : OpenPartialHomeomorph X ℂ} {F : X → OnePoint ℂ}

/-- `h` is meromorphic at `p` in the chart there. -/
def MeroAt (h : X → ℂ) (p : X) : Prop :=
  MeromorphicAt (fun z => h ((chartAt ℂ p).symm z)) (chartAt ℂ p p)

/-- `h` is meromorphic on the surface. -/
def Mero (h : X → ℂ) : Prop := ∀ p, MeroAt h p

/-- The order of `h` at `p`: positive at a zero, negative at a pole, `⊤` if `h` is `0` near `p`. -/
def ord (h : X → ℂ) (p : X) : WithTop ℤ :=
  meromorphicOrderAt (fun z => h ((chartAt ℂ p).symm z)) (chartAt ℂ p p)

lemma change_near (hp : p ∈ e.source) (h : X → ℂ) :
    (fun z => h ((chartAt ℂ p).symm z)) ∘ (fun z => chartAt ℂ p (e.symm z)) =ᶠ[𝓝 (e p)]
      fun z => h (e.symm z) := by
  filter_upwards [near_chart hp ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with z hz
  simp [(chartAt ℂ p).left_inv hz]

/-- The order may be computed in every chart. -/
lemma ord_eq (he : e ∈ Charts X) (hp : p ∈ e.source) (h : X → ℂ) :
    ord h p = meromorphicOrderAt (fun z => h (e.symm z)) (e p) := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  rw [← meromorphicOrderAt_congr ((change_near hp h).filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_comp_of_deriv_ne_zero (change_analytic he hX hp (mem_chart_source ℂ p))
      (change_deriv he hX hp (mem_chart_source ℂ p)), e.left_inv hp]
  rfl

lemma meroAt_iff (he : e ∈ Charts X) (hp : p ∈ e.source) :
    MeroAt h p ↔ MeromorphicAt (fun z => h (e.symm z)) (e p) := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  rw [← MeromorphicAt.meromorphicAt_congr ((change_near hp h).filter_mono nhdsWithin_le_nhds),
    meromorphicAt_comp_iff_of_deriv_ne_zero (change_analytic he hX hp (mem_chart_source ℂ p))
      (change_deriv he hX hp (mem_chart_source ℂ p)), e.left_inv hp]
  rfl

lemma ord_congr (hk : h =ᶠ[𝓝[≠] p] k) : ord h p = ord k p :=
  meromorphicOrderAt_congr (near_chart_ne (mem_chart_source ℂ p) hk)

lemma MeroAt.congr (hh : MeroAt h p) (hk : h =ᶠ[𝓝[≠] p] k) : MeroAt k p :=
  MeromorphicAt.congr hh (near_chart_ne (mem_chart_source ℂ p) hk)

lemma MeroAt.mul (hh : MeroAt h p) (hk : MeroAt k p) : MeroAt (h * k) p := MeromorphicAt.mul hh hk
lemma MeroAt.inv (hh : MeroAt h p) : MeroAt h⁻¹ p := MeromorphicAt.inv hh
lemma ord_mul (hh : MeroAt h p) (hk : MeroAt k p) : ord (h * k) p = ord h p + ord k p :=
  meromorphicOrderAt_mul hh hk
lemma ord_inv : ord h⁻¹ p = -ord h p := meromorphicOrderAt_inv

lemma ord_eq_top : ord h p = ⊤ ↔ ∀ᶠ x in 𝓝[≠] p, h x = 0 := by
  rw [ord, meromorphicOrderAt_eq_top_iff]
  exact ⟨fun H => of_near_chart_ne (mem_chart_source ℂ p) H,
    fun H => near_chart_ne (mem_chart_source ℂ p) H⟩

/-- Near a point where `h` does not vanish identically, all other orders are `0`. -/
lemma ord_near (hh : MeroAt h p) (hn : ord h p ≠ ⊤) : ∀ᶠ x in 𝓝[≠] p, ord h x = 0 := by
  have a := MeromorphicAt.eventually_analyticAt hh
  have b := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp hn
  have hp := mem_chart_source ℂ p
  have key : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), ord h ((chartAt ℂ p).symm z) = 0 := by
    filter_upwards [a, b, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hp))] with z ha hb ht
    rw [ord_eq (IsManifold.chart_mem_maximalAtlas p) ((chartAt ℂ p).map_target ht),
      (chartAt ℂ p).right_inv ht, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hb]
    rfl
  exact of_near_chart_ne hp key

/-- On a connected surface a meromorphic function is `0` near all points or near none. -/
lemma ord_top [T1Space X] [PreconnectedSpace X] (hh : Mero h) {q : X} (hq : ord h q ≠ ⊤) (p : X) :
    ord h p ≠ ⊤ := by
  let S := {x | ord h x = ⊤}
  have whole {x : X} {P : X → Prop} (hx : P x) (hy : ∀ᶠ y in 𝓝[≠] x, P y) : ∀ᶠ y in 𝓝 x, P y := by
    filter_upwards [eventually_nhdsWithin_iff.mp hy] with y k
    by_cases e : y = x
    · exact e ▸ hx
    · exact k e
  have o : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx => by
    refine whole (P := fun y => y ∈ S) hx ?_
    filter_upwards [eventually_eventually_nhdsWithin.mpr (ord_eq_top.mp hx),
      self_mem_nhdsWithin] with y hy hn
    rw [isOpen_compl_singleton.nhdsWithin_eq hn] at hy
    exact ord_eq_top.mpr (hy.filter_mono nhdsWithin_le_nhds)
  have cl : IsClosed S := by
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
    refine whole (P := fun y => y ∈ Sᶜ) hx ?_
    filter_upwards [ord_near (hh x) hx] with y hy ht
    exact WithTop.zero_ne_top (hy.symm.trans ht)
  intro hp
  have := IsClopen.eq_univ ⟨cl, o⟩ ⟨p, hp⟩
  exact hq (show q ∈ S from this ▸ mem_univ q)

/-- The exceptional points on a compact surface are finite in number. -/
lemma finite_of_near [CompactSpace X] {P : X → Prop} (h : ∀ p, ∀ᶠ x in 𝓝[≠] p, ¬ P x) :
    {x | P x}.Finite := by
  by_contra hi
  obtain ⟨x, hx⟩ := Set.Infinite.exists_accPt_principal hi
  exact (accPt_iff_frequently_nhdsNE.mp hx) (h x)

/-! ### Maps to the sphere -/

lemma zeroPart (hF : HoloAt F p) (hi : F p ≠ OnePoint.infty) : HoloAt (toC ∘ F) p := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have : HoloAt (finChart ∘ F) p :=
    ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas finChart_mem (by simpa using hi)) hF
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hF.continuousAt (isOpen_compl_singleton.mem_nhds hi)] with x hx
  exact (finChart_eq hx).symm

lemma near_infty (hF : HoloAt F p) (hi : F p = OnePoint.infty) :
    toC ∘ F =ᶠ[𝓝 p] fun x => (infChart (F x))⁻¹ := by
  have : F p ∈ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := by simp [hi]
  filter_upwards [hF.continuousAt (isOpen_compl_singleton.mem_nhds this)] with x hx
  rw [infChart_eq hx, inv_inv]; rfl

lemma mero_toC (hF : Holo F) : Mero (toC ∘ F) := by
  intro p
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hp := mem_chart_source ℂ p
  by_cases hi : F p = OnePoint.infty
  · have a := HoloAt.analytic (hF p) hX infChart_mem hp (by simp [hi])
    exact (show MeroAt (fun x => (infChart (F x))⁻¹) p from a.meromorphicAt.inv).congr
      ((near_infty (hF p) hi).symm.filter_mono nhdsWithin_le_nhds)
  · exact (HoloAt.analytic (zeroPart (hF p) hi) hX (IsManifold.chart_mem_maximalAtlas _) hp
      (mem_chart_source ℂ _)).meromorphicAt

lemma order_ram (hF : HoloAt F p) (hr : ram F p ≠ 0) {c : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (hc : c ∈ Charts (OnePoint ℂ)) (hq : F p ∈ c.source) (c0 : c (F p) = 0) :
    meromorphicOrderAt (fun z => c (F ((chartAt ℂ p).symm z))) (chartAt ℂ p p) = (ram F p : ℤ) := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hp := mem_chart_source ℂ p
  have a := hF.analytic hX hc hp hq
  have r := ram_eq hF hX hc hp hq
  simp only [c0, sub_zero] at r
  have t : analyticOrderAt (inCharts (chartAt ℂ p) c F) (chartAt ℂ p p) ≠ ⊤ := by
    intro ht; rw [r] at hr; exact hr (by unfold analyticOrderNatAt; erw [ht]; rfl)
  have := a.meromorphicOrderAt_eq
  rw [← Nat.cast_analyticOrderNatAt t] at this
  rw [r]; exact this

/-- At a zero the order is the ramification index of the map to the sphere. -/
lemma ord_zero (hF : HoloAt F p) (h0 : F p = ((0 : ℂ) : OnePoint ℂ)) (hr : ram F p ≠ 0) :
    ord (toC ∘ F) p = (ram F p : ℤ) := by
  have hi : F p ≠ OnePoint.infty := by simp [h0]
  rw [← order_ram hF hr finChart_mem (by simp [h0]) (by simp [h0])]
  refine ord_congr (k := fun x => finChart (F x)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hF.continuousAt (isOpen_compl_singleton.mem_nhds hi))] with x hx
  exact (finChart_eq hx).symm

/-- At a pole the order is minus the ramification index. -/
lemma ord_infty (hF : HoloAt F p) (hi : F p = OnePoint.infty) (hr : ram F p ≠ 0) :
    ord (toC ∘ F) p = -(ram F p : ℤ) := by
  rw [ord_congr ((near_infty hF hi).filter_mono nhdsWithin_le_nhds)]
  rw [show (fun x => (infChart (F x))⁻¹) = (fun x => infChart (F x))⁻¹ from rfl, ord_inv]
  exact congrArg _ (order_ram hF hr infChart_mem (by simp [hi]) (by simp [hi]))

/-- At all other points the order is `0`. -/
lemma ord_other (hF : HoloAt F p) (h0 : F p ≠ ((0 : ℂ) : OnePoint ℂ))
    (hi : F p ≠ OnePoint.infty) : ord (toC ∘ F) p = 0 := by
  have a := HoloAt.analytic (zeroPart hF hi) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ p) (mem_chart_source ℂ _)
  have : toC (F p) ≠ 0 := fun h => h0 (by rw [← coe_toC hi, h])
  have := a.meromorphicOrderAt_eq
  rw [a.analyticOrderAt_eq_zero.mpr (by simpa [inCharts] using ‹toC (F p) ≠ 0›)] at this
  exact this

end Arche.Lessons.RiemannSurfaces.Functions
