import Arche.Lessons.GeoRiemannRoch.Laurent

/-! Meromorphic functions and forms on a compact Riemann surface, and their divisors, as in
`geo.riemann-roch.divisor`. Both are treated at once: `Mer 0` consists of the functions and `Mer 1`
of the forms `a dz`, given by their coefficients in the charts. The value at a point is always the
coefficient of `z⁰` in the Laurent series, so two of them are equal if they agree near each point. -/

open Set Topology Filter Complex Metric
open scoped ContDiff Manifold Real
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Mero
open Shared Lift Laurent PrincipalParts Residues

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Meromorphic coefficients that change by the factor `τ'ᵏ`. -/
def Raw (k : ℤ) (s : Chart X → ℂ → ℂ) : Prop :=
  (∀ e : Chart X, ∀ z ∈ e.1.target, MeromorphicAt (s e) z) ∧
  ∀ e e' : Chart X, ∀ z ∈ ov e e', s e =ᶠ[𝓝[≠] z] fun w => (deriv (tr e e') w)^k * s e' (tr e e' w)

/-- The meromorphic functions (`k = 0`) and forms (`k = 1`). -/
def Mer (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (k : ℤ) :
    Submodule ℂ (Chart X → ℂ → ℂ) where
  carrier := {s | Raw k s ∧ (∀ e : Chart X, ∀ z ∈ e.1.target, s e z = cf (s e) z 0) ∧
    ∀ e : Chart X, ∀ z ∉ e.1.target, s e z = 0}
  zero_mem' := ⟨⟨fun _ _ _ => MeromorphicAt.const 0 _, fun _ _ _ _ => by simp; rfl⟩,
    fun e z _ => by rw [cf_an (b := fun _ => 0) analyticAt_const (by rfl)]; rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {s t} ⟨⟨s1, s2⟩, s3, s4⟩ ⟨⟨t1, t2⟩, t3, t4⟩ =>
    ⟨⟨fun e z hz => (s1 e z hz).add (t1 e z hz), fun e e' z hz => by
      filter_upwards [s2 e e' z hz, t2 e e' z hz] with w h1 h2
      simp only [Pi.add_apply]; rw [h1, h2]; ring⟩, fun e z hz => by
      have := cf_lin (s1 e z hz) (t1 e z hz) 1 1 0
      simp only [one_mul] at this
      rw [Pi.add_apply, Pi.add_apply, s3 e z hz, t3 e z hz, ← this]; rfl, fun e z hz => by
      simp [s4 e z hz, t4 e z hz]⟩
  smul_mem' := fun c s ⟨⟨s1, s2⟩, s3, s4⟩ =>
    ⟨⟨fun e z hz => (MeromorphicAt.const c z).mul (s1 e z hz), fun e e' z hz => by
      filter_upwards [s2 e e' z hz] with w h1
      simp only [Pi.smul_apply, smul_eq_mul]; rw [h1]; ring⟩, fun e z hz => by
      have := cf_lin (s1 e z hz) (s1 e z hz) c 0 0
      simp only [zero_mul, add_zero] at this
      rw [Pi.smul_apply, Pi.smul_apply, s3 e z hz, smul_eq_mul, ← this]; rfl, fun e z hz => by
      simp [s4 e z hz]⟩

/-- The order at a point. -/
def ord (s : Chart X → ℂ → ℂ) (x : X) : WithTop ℤ := meromorphicOrderAt (s (ph x)) (pt x)

open Classical in
/-- The same coefficients, with the normal values. -/
def nf (s : Chart X → ℂ → ℂ) (e : Chart X) (z : ℂ) : ℂ := if z ∈ e.1.target then cf (s e) z 0 else 0

variable [IsManifold 𝓘(ℂ) 1 X] {k j : ℤ} {s t : Chart X → ℂ → ℂ}

lemma tr_punct {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') :
    Tendsto (tr e e') (𝓝[≠] z) (𝓝[≠] (tr e e' z)) := (tr_deriv hz).tendsto_nhdsNE (tr_ne hz)

lemma ph_ov {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) : z ∈ ov e (ph (e.1.symm z)) :=
  mem_ov.2 ⟨hz, mem_chart_source ℂ _⟩

lemma target_near {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) : ∀ᶠ w in 𝓝[≠] z, w ∈ e.1.target :=
  (e.1.open_target.mem_nhds hz) |> fun h => mem_nhdsWithin_of_mem_nhds h

lemma nf_near (hs : Raw k s) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) :
    nf s e =ᶠ[𝓝[≠] z] s e := by
  filter_upwards [(hs.1 e z hz).eventually_analyticAt, target_near hz] with w h1 h2
  rw [nf, ite_eq_left h2, cf_an h1 (by rfl)]

lemma nf_mem (hs : Raw k s) : nf s ∈ Mer X k := by
  refine ⟨⟨fun e z hz => (hs.1 e z hz).congr (nf_near hs hz).symm, fun e e' z hz => ?_⟩,
    fun e z hz => ?_, fun e z hz => ite_eq_right hz⟩
  · filter_upwards [nf_near hs (mem_ov.1 hz).1, hs.2 e e' z hz,
      (tr_punct hz).eventually (nf_near hs (mem_ov.1 (tr_maps hz)).1)] with w h1 h2 h3
    rw [h1, h2, h3]
  · rw [cf_congr (nf_near hs hz), nf, ite_eq_left hz]

lemma ext_near (hs : s ∈ Mer X k) (ht : t ∈ Mer X k)
    (h : ∀ x : X, s (ph x) =ᶠ[𝓝[≠] (pt x)] t (ph x)) : s = t := by
  ext e z
  by_cases hz : z ∈ e.1.target
  · rw [hs.2.1 e z hz, ht.2.1 e z hz]
    refine cf_congr ?_ 0
    filter_upwards [hs.1.2 e _ z (ph_ov hz), ht.1.2 e _ z (ph_ov hz),
      (tr_punct (ph_ov hz)).eventually (h (e.1.symm z))] with w h1 h2 h3
    rw [h1, h2, h3]
  · rw [hs.2.2 e z hz, ht.2.2 e z hz]

lemma dtr_order {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') :
    AnalyticAt ℂ (fun w => (deriv (tr e e') w)^k) z ∧ (deriv (tr e e') z)^k ≠ 0 :=
  ⟨(tr_analytic e e' z hz).deriv.fun_zpow (tr_ne hz), zpow_ne_zero _ (tr_ne hz)⟩

/-- The order does not depend on the chart. -/
lemma ord_chart (hs : Raw k s) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) :
    meromorphicOrderAt (s e) z = ord s (e.1.symm z) := by
  have h := ph_ov hz
  obtain ⟨a, n⟩ := dtr_order (k := k) h
  rw [meromorphicOrderAt_congr (hs.2 e _ z h)]
  have := meromorphicOrderAt_mul_of_ne_zero (f := s (ph (e.1.symm z)) ∘ tr e (ph (e.1.symm z))) a n
  refine Eq.trans this ?_
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero (tr_analytic _ _ z h) (tr_ne h)]; rfl

/-- Where the order is not negative, the coefficients are holomorphic. -/
lemma mer_an (hs : s ∈ Mer X k) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target)
    (h : 0 ≤ ord s (e.1.symm z)) : AnalyticAt ℂ (s e) z := by
  rw [← ord_chart hs.1 hz, (hs.1.1 e z hz).meromorphicOrderAt_nonneg_iff] at h
  obtain ⟨g, hg, eq⟩ := h
  refine hg.congr ?_
  have v : s e z = g z := (hs.2.1 e z hz).trans (cf_an hg eq)
  have := eventually_nhdsWithin_iff.1 eq
  filter_upwards [this] with w hw
  by_cases hne : w = z
  · rw [hne, v]
  · exact (hw hne).symm

/-! ### Products -/

lemma raw_mul (hs : Raw j s) (ht : Raw k t) : Raw (j + k) fun e z => s e z * t e z :=
  ⟨fun e z hz => (hs.1 e z hz).mul (ht.1 e z hz), fun e e' z hz => by
    have ne : ov e e' ∈ 𝓝[≠] z := mem_nhdsWithin_of_mem_nhds ((ov_open e e').mem_nhds hz)
    filter_upwards [hs.2 e e' z hz, ht.2 e e' z hz, ne] with w h1 h2 h3
    rw [h1, h2, zpow_add₀ (tr_ne h3)]; ring⟩

lemma raw_inv (hs : Raw k s) : Raw (-k) fun e z => (s e z)⁻¹ :=
  ⟨fun e z hz => (hs.1 e z hz).inv, fun e e' z hz => by
    filter_upwards [hs.2 e e' z hz] with w h1
    rw [h1, mul_inv, zpow_neg]⟩

/-- The product. -/
def prod (s t : Chart X → ℂ → ℂ) := nf fun e z => s e z * t e z
/-- The inverse. -/
def inv (s : Chart X → ℂ → ℂ) := nf fun e z => (s e z)⁻¹

lemma prod_mem (hs : s ∈ Mer X j) (ht : t ∈ Mer X k) : prod s t ∈ Mer X (j + k) :=
  nf_mem (raw_mul hs.1 ht.1)
lemma inv_mem (hs : s ∈ Mer X k) : inv s ∈ Mer X (-k) := nf_mem (raw_inv hs.1)

lemma prod_near (hs : s ∈ Mer X j) (ht : t ∈ Mer X k) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) :
    prod s t e =ᶠ[𝓝[≠] z] fun z => s e z * t e z := nf_near (raw_mul hs.1 ht.1) hz
lemma inv_near (hs : s ∈ Mer X k) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) :
    inv s e =ᶠ[𝓝[≠] z] fun z => (s e z)⁻¹ := nf_near (raw_inv hs.1) hz

lemma ord_prod (hs : s ∈ Mer X j) (ht : t ∈ Mer X k) (x : X) :
    ord (prod s t) x = ord s x + ord t x := by
  rw [ord, meromorphicOrderAt_congr (prod_near hs ht (pt_mem x))]
  exact meromorphicOrderAt_mul (hs.1.1 _ _ (pt_mem x)) (ht.1.1 _ _ (pt_mem x))

lemma ord_inv (hs : s ∈ Mer X k) (x : X) : ord (inv s) x = -ord s x := by
  rw [ord, meromorphicOrderAt_congr (inv_near hs (pt_mem x))]
  exact meromorphicOrderAt_inv

/-! ### Zeros and poles -/

/-- Something that holds near `pt x`, except perhaps there, holds near `x`, except perhaps there. -/
lemma carry {P : X → Prop} {x : X} (h : ∀ᶠ z in 𝓝[≠] (pt x), P ((ph x).1.symm z)) :
    ∀ᶠ y in 𝓝[≠] x, P y := by
  have hx : x ∈ (ph x).1.source := mem_chart_source ℂ x
  have n := eventually_nhdsWithin_iff.1 h
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [((ph x).1.continuousAt hx).eventually n, (ph x).1.open_source.mem_nhds hx]
    with y h1 h2 h3
  have := h1 fun k => h3 ((ph x).1.injOn h2 hx k)
  rwa [(ph x).1.left_inv h2] at this

lemma zero_or (hs : s ∈ Mer X k) (x : X) :
    (ord s x = ⊤ → ∀ᶠ y in 𝓝[≠] x, ord s y = ⊤) ∧ (ord s x ≠ ⊤ → ∀ᶠ y in 𝓝[≠] x, ord s y = 0) := by
  have t := target_near (pt_mem x)
  have m := hs.1.1 _ _ (pt_mem x)
  constructor <;> intro h
  · refine carry ?_
    filter_upwards [t, eventually_eventually_nhdsWithin.2 (meromorphicOrderAt_eq_top_iff.1 h),
      self_mem_nhdsWithin] with z h1 h2 h3
    rw [← ord_chart (e := ph x) hs.1 h1, meromorphicOrderAt_eq_top_iff]
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (by rwa [(isOpen_compl_singleton.nhdsWithin_eq h3)] at h2)
  · refine carry ?_
    filter_upwards [t, m.eventually_analyticAt,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero m).1 h] with z h1 h2 h3
    rw [← ord_chart (e := ph x) hs.1 h1, h2.meromorphicOrderAt_eq, h2.analyticOrderAt_eq_zero.2 h3]; rfl

lemma ne_top [ConnectedSpace X] (hs : s ∈ Mer X k) (h0 : s ≠ 0) (x : X) : ord s x ≠ ⊤ := by
  have loc : IsLocallyConstant fun x => ord s x = ⊤ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases h : ord s x = ⊤
    · filter_upwards [eventually_nhdsWithin_iff.1 ((zero_or hs x).1 h)] with y hy
      by_cases e : y = x
      · rw [e]
      · simp [h, hy e]
    · filter_upwards [eventually_nhdsWithin_iff.1 ((zero_or hs x).2 h)] with y hy
      by_cases e : y = x
      · rw [e]
      · simp [h, hy e]
  intro h
  refine h0 (ext_near hs (Mer X k).zero_mem fun y => ?_)
  have : ord s y = ⊤ := by
    have := loc.apply_eq_of_preconnectedSpace x y
    simp only [h] at this; exact this.symm ▸ trivial
  exact meromorphicOrderAt_eq_top_iff.1 this

lemma fin_ord [CompactSpace X] [ConnectedSpace X] (hs : s ∈ Mer X k) (h0 : s ≠ 0) :
    {x | (ord s x).untop₀ ≠ 0}.Finite := by
  have U : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ≠ x → ord s y = 0 := fun x =>
    ⟨_, eventually_nhdsWithin_iff.1 ((zero_or hs x).2 (ne_top hs h0 x)), fun y hy => hy⟩
  choose U hU hz using U
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  by_cases e : y = x
  · rw [e]; exact hx
  · exact absurd (by rw [hz x y hy' e]; rfl) hy

open Classical in
/-- The divisor `∑ ord_x(s) x`. -/
def dv (s : Chart X → ℂ → ℂ) : X →₀ ℤ :=
  if h : {x | (ord s x).untop₀ ≠ 0}.Finite then
    { support := h.toFinset, toFun := fun x => (ord s x).untop₀, mem_support_toFun := by simp }
  else 0

lemma dv_spec [CompactSpace X] [ConnectedSpace X] (hs : s ∈ Mer X k) (h0 : s ≠ 0) (x : X) :
    ord s x = (dv s x : ℤ) := by
  have : dv s x = (ord s x).untop₀ := by rw [dv, dite_eq_left (fin_ord hs h0)]; rfl
  rw [this, WithTop.coe_untop₀_of_ne_top (ne_top hs h0 x)]

/-- The degree of a divisor. -/
def deg (D : X →₀ ℤ) : ℤ := D.sum fun _ n => n

lemma deg_add (D E : X →₀ ℤ) : deg (D + E) = deg D + deg E :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
lemma deg_neg (D : X →₀ ℤ) : deg (-D) = -deg D := by
  have := deg_add D (-D); rw [add_neg_cancel] at this; simp [deg] at this ⊢; linarith
lemma deg_sub (D E : X →₀ ℤ) : deg (D - E) = deg D - deg E := by
  rw [sub_eq_add_neg, deg_add, deg_neg]; ring

/-! ### The sum of the residues -/

variable [T2Space X] [CompactSpace X]

lemma form_off (hs : s ∈ Mer X 1) {S : Finset X} (h : ∀ x ∉ S, 0 ≤ ord s x) : FormOff S s where
  holo e z hz hS := (mer_an hs hz (h _ hS)).differentiableAt
  change e e' z hz hS := by
    have a1 := (mer_an hs (mem_ov.1 hz).1 (h _ hS)).continuousAt
    have a2 := mer_an hs (mem_ov.1 (tr_maps hz)).1 (by rw [tr_symm hz]; exact h _ hS)
    have a3 : ContinuousAt (fun w => deriv (tr e e') w * s e' (tr e e' w)) z :=
      (tr_analytic e e' z hz).deriv.continuousAt.mul
        (a2.continuousAt.comp (f := tr e e') (tr_deriv hz).continuousAt)
    have := (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE a1 a3).1
      (by simpa using hs.1.2 e e' z hz)
    exact this.eq_of_nhds

theorem res_zero (hs : s ∈ Mer X 1) {S : Finset X} (h : ∀ x ∉ S, 0 ≤ ord s x) :
    ∑ x ∈ S, res (s (ph x)) (pt x) = 0 := residue_sum (form_off hs h)

end Arche.Lessons.GeoRiemannRoch.Mero
