import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Arche.Lessons.Manifolds.ChartFields
import Arche.Lessons.Manifolds.FlowSmooth

/-! The flow of a smooth vector field on a manifold (the atom `geo.manifolds.flow.proof`).

The equation in a chart is the one of `FlowSmooth.lean`; uniqueness, existence for a short time and
smoothness there are used as the atom cites them. The gluing along the curve, the group law, the
smoothness on the whole domain, the escape from compact sets and completeness are proved here. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields
namespace Arche.Lessons.Manifolds.Flow

universe u
variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]

/-- A smooth vector field. -/
abbrev Smooth (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M))

/-- An open interval that contains `0`. -/
structure Interval (K : Set ℝ) : Prop where
  isOpen : IsOpen K
  ord : K.OrdConnected
  zero : 0 ∈ K

/-- The largest interval: the union of the intervals of all integral curves with the start `p`. -/
def J (X : (x : M) → TangentSpace I x) (p : M) : Set ℝ :=
  {t | ∃ γ K, Interval K ∧ t ∈ K ∧ IsMIntegralCurveOn (I := I) γ X K ∧ γ 0 = p}

open Classical in
/-- `φ_t(p)`: the value at `t` of an integral curve with the start `p` (and `p` for `t ∉ J_p`). -/
def φ (X : (x : M) → TangentSpace I x) (t : ℝ) (p : M) : M :=
  if h : t ∈ J X p then h.choose t else p

/-- The domain of the flow. -/
def D (X : (x : M) → TangentSpace I x) : Set (ℝ × M) := {z | z.1 ∈ J X z.2}

variable {X : (x : M) → TangentSpace I x}

/-! ### Curves in a chart -/

/-- The equation in the chart `c` has a smooth right side. -/
lemma loc_contDiffOn (hX : Smooth I X) (c : Chart I M E) :
    ContDiffOn ℝ ∞ (loc c X) c.target := fun _ hu =>
  (loc_smooth c hu (hX _)).contDiffWithinAt

/-- An integral curve solves the equation in the chart. -/
lemma to_chart (c : Chart I M E) {γ : ℝ → M} {K : Set ℝ} (hK : IsOpen K)
    (hγ : IsMIntegralCurveOn (I := I) γ X K) {t : ℝ} (ht : t ∈ K) (hs : γ t ∈ c.source) :
    HasDerivAt (fun s => c (γ s)) (loc c X (c (γ t))) t := by
  have h1 := (hγ t ht).hasMFDerivAt (hK.mem_nhds ht)
  let v : E := X (γ t)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => c (γ s)) t
      ((d c (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :=
    (c.mdifferentiableAt (by simp) hs).hasMFDerivAt.comp t h1
  rw [loc_apply c X hs]
  have h3 : HasFDerivAt (fun s => c (γ s))
      ((d c (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) t := h2.hasFDerivAt
  refine h3.hasDerivAt.congr_deriv ?_
  show d c (γ t) ((1 : ℝ) • v) = d c (γ t) v
  rw [one_smul]

/-- A solution of the equation in the chart gives an integral curve. -/
lemma of_chart (c : Chart I M E) {y : ℝ → E} {K : Set ℝ} (hy : ∀ t ∈ K, y t ∈ c.target ∧
    HasDerivAt y (loc c X (y t)) t) : IsMIntegralCurveOn (I := I) (fun s => c.symm (y s)) X K := by
  intro t ht
  obtain ⟨h1, h2⟩ := hy t ht
  have h3 := (c.symm.mdifferentiableAt (by simp) h1).hasMFDerivAt.comp t h2.hasFDerivAt.hasMFDerivAt
  refine HasMFDerivAt.hasMFDerivWithinAt ?_
  let v : E := X (c.symm (y t))
  have h4 : e c (y t) (d c (c.symm (y t)) v) = v := by
    have := e_d c (mem_source c h1) v
    rwa [right_inv c h1] at this
  have h5 : (1 : ℝ →L[ℝ] ℝ).smulRight v = (e c (y t)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (d c (c.symm (y t)) v)) := by
    refine ContinuousLinearMap.ext_ring ?_
    show (1 : ℝ) • v = e c (y t) ((1 : ℝ) • d c (c.symm (y t)) v)
    rw [one_smul, one_smul, h4]
  exact (congrArg (HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => c.symm (y s)) t) h5).mpr h3

/-! ### Step 1: uniqueness and the longest curve -/

/-- Two integral curves with a common value agree near that time. -/
lemma unique_near (hX : Smooth I X) {γ δ : ℝ → M} {K : Set ℝ} (hK : IsOpen K)
    (hγ : IsMIntegralCurveOn (I := I) γ X K) (hδ : IsMIntegralCurveOn (I := I) δ X K) {t : ℝ}
    (ht : t ∈ K) (h : γ t = δ t) : ∀ᶠ s in 𝓝 t, γ s = δ s := by
  let c := chart I (γ t)
  have hc : c.source ∈ 𝓝 (γ t) := c.open_source.mem_nhds (mem_chart (γ t))
  have h1 := ((hγ t ht).hasMFDerivAt (hK.mem_nhds ht)).continuousAt.preimage_mem_nhds hc
  have h2 := ((hδ t ht).hasMFDerivAt (hK.mem_nhds ht)).continuousAt.preimage_mem_nhds (h ▸ hc)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (hK.mem_nhds ht) (inter_mem h1 h2))
  rw [Real.ball_eq_Ioo] at hb
  have hsol : ∀ β : ℝ → M, IsMIntegralCurveOn (I := I) β X K →
      (∀ s ∈ Ioo (t - ε) (t + ε), β s ∈ c.source) →
      FlowSmooth.Sol (loc c X) c.target (fun s => c (β (s + t))) (-ε) ε := by
    intro β hβ hs
    have hm : ∀ s ∈ Ioo (-ε) ε, s + t ∈ Ioo (t - ε) (t + ε) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨by linarith, hε, fun s h => mem_target c (hs _ (hm s h)), fun s h =>
      (to_chart c hK hβ (hb (hm s h)).1 (hs _ (hm s h))).comp_add_const s t⟩
  filter_upwards [Ioo_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)] with s hs
  have hs' : s - t ∈ Ioo (-ε) ε := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := FlowSmooth.unique c.open_target ((loc_contDiffOn hX c).of_le (by simp))
    (hsol γ hγ fun s h => (hb h).2.1) (hsol δ hδ fun s h => (hb h).2.2) (by simp [h]) hs' hs'
  simp only [sub_add_cancel] at this
  rw [← left_inv c (hb hs).2.1, this, left_inv c (hb hs).2.2]

/-- Two integral curves on an open interval with one common value are equal. -/
theorem unique (hX : Smooth I X) {γ δ : ℝ → M} {K : Set ℝ} (hK : IsOpen K) (hK' : K.OrdConnected)
    (hγ : IsMIntegralCurveOn (I := I) γ X K) (hδ : IsMIntegralCurveOn (I := I) δ X K) {t₀ : ℝ}
    (ht₀ : t₀ ∈ K) (h : γ t₀ = δ t₀) : EqOn γ δ K := by
  have hA : IsOpen {t | t ∈ K ∧ γ t = δ t} := isOpen_iff_mem_nhds.2 fun t ht =>
    (hK.eventually_mem ht.1).and (unique_near hX hK hγ hδ ht.1 ht.2)
  -- the times with different values form an open set, because `M` is Hausdorff
  have hB : IsOpen {t | t ∈ K ∧ γ t ≠ δ t} := isOpen_iff_mem_nhds.2 fun t ht =>
    (hK.eventually_mem ht.1).and
      ((((hγ t ht.1).hasMFDerivAt (hK.mem_nhds ht.1)).continuousAt.prodMk
        ((hδ t ht.1).hasMFDerivAt (hK.mem_nhds ht.1)).continuousAt).preimage_mem_nhds
          (isClosed_diagonal.isOpen_compl.mem_nhds ht.2))
  intro t ht
  by_contra hne
  obtain ⟨s, -, h1, h2⟩ := hK'.isPreconnected _ _ hA hB
    (fun s hs => (em (γ s = δ s)).imp (⟨hs, ·⟩) (⟨hs, ·⟩)) ⟨t₀, ht₀, ht₀, h⟩ ⟨t, ht, ht, hne⟩
  exact h2.2 h1.2

/-- Every integral curve with the start `p` is a part of `γ_p`. -/
lemma glue (hX : Smooth I X) {γ : ℝ → M} {K : Set ℝ} (hK : Interval K)
    (hγ : IsMIntegralCurveOn (I := I) γ X K) : K ⊆ J X (γ 0) ∧ EqOn γ (φ X · (γ 0)) K := by
  have h1 : K ⊆ J X (γ 0) := fun t ht => ⟨γ, K, hK, ht, hγ, rfl⟩
  refine ⟨h1, fun t ht => ?_⟩
  have h := h1 ht
  show γ t = φ X t (γ 0)
  rw [φ, dite_eq_left h]
  obtain ⟨K', hK', ht', h2, h3⟩ := h.choose_spec
  exact unique hX (hK.isOpen.inter hK'.isOpen) (hK.ord.inter hK'.ord) (hγ.mono inter_subset_left)
    (h2.mono inter_subset_right) ⟨hK.zero, hK'.zero⟩ h3.symm ⟨ht, ht'⟩

/-- In a chart around `q` the flow is the flow of the equation there: it is defined and smooth on
a product neighbourhood of `(0, q)`. -/
lemma local_flow (hX : Smooth I X) (q : M) : ∃ ε > 0, ∃ V : Set M, IsOpen V ∧ q ∈ V ∧
    ∀ z ∈ Ioo (-ε) ε ×ˢ V, z ∈ D X ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ X z.1 z.2) z := by
  let c := chart I q
  have hf := loc_contDiffOn hX c
  have hf1 : ContDiffOn ℝ 1 (loc c X) c.target := hf.of_le (by simp)
  obtain ⟨hO, hU, hS⟩ := FlowSmooth.flow_smooth c.open_target hf
  obtain ⟨m1, m2, -⟩ := FlowSmooth.flow_maximal c.open_target hf1
  set f := loc c X
  have hq : c q ∈ c.target := mem_target c (mem_chart q)
  obtain ⟨A, hA, W, hW, hAW⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds (m1 _ hq).2.2.1)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hA
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hb
  obtain ⟨W', hW'W, hW', hqW⟩ := mem_nhds_iff.1 hW
  have hV : IsOpen (c.source ∩ c ⁻¹' W') :=
    c.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_source hW'
  have key : ∀ z ∈ Ioo (-ε) ε ×ˢ (c.source ∩ c ⁻¹' W'), (z.1, c z.2) ∈ FlowSmooth.D f c.target ∧
      z ∈ D X ∧ φ X z.1 z.2 = c.symm (FlowSmooth.flow f c.target z.1 (c z.2)) := by
    rintro ⟨t, x⟩ ⟨ht, hx, hxW⟩
    have hd : (t, c x) ∈ FlowSmooth.D f c.target := hAW ⟨hb ht, hW'W hxW⟩
    obtain ⟨i1, i2, i3, i4⟩ := m1 (c x) (mem_target c hx)
    have h := glue hX (γ := fun s => c.symm (FlowSmooth.flow f c.target s (c x)))
      ⟨i1, i2, i3⟩ (of_chart c fun s hs => (m2 s _ hs).2)
    have h0 : c.symm (FlowSmooth.flow f c.target 0 (c x)) = x := by rw [i4, left_inv c hx]
    simp only [h0] at h
    exact ⟨hd, h.1 hd, (h.2 hd).symm⟩
  refine ⟨ε, hε, _, hV, ⟨mem_chart q, hqW⟩, fun z hz => ⟨(key z hz).2.1, ?_⟩⟩
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun z : ℝ × M => (z.1, c z.2)) z :=
    contMDiffAt_fst.prodMk_space ((c.contMDiffOn.contMDiffAt
      (c.open_source.mem_nhds hz.2.1)).comp z contMDiffAt_snd)
  have hd := (key z hz).1
  have h2 := ContMDiffAt.comp z (g := fun p : ℝ × E => FlowSmooth.flow f c.target p.1 p.2)
    (f := fun z : ℝ × M => (z.1, c z.2)) (hS.contDiffAt (hO.mem_nhds hd)).contMDiffAt h1
  have h3 := ContMDiffAt.comp z (g := c.symm)
    (f := fun z : ℝ × M => FlowSmooth.flow f c.target z.1 (c z.2))
    (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds (hU hd))) h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.prod hV).mem_nhds hz] with w hw using (key w hw).2.2

/-- The curve `γ_p` of (a). -/
lemma maximal (hX : Smooth I X) (p : M) : Interval (J X p) ∧ φ X 0 p = p ∧
    IsMIntegralCurveOn (I := I) (φ X · p) X (J X p) := by
  have h0 : (0 : ℝ) ∈ J X p := by
    obtain ⟨ε, hε, V, -, hp, h⟩ := local_flow hX p
    exact (h (0, p) ⟨⟨by simpa using hε, hε⟩, hp⟩).1
  have hO : IsOpen (J X p) := isOpen_iff_mem_nhds.2 fun t ⟨γ, K, hK, ht, hγ, h⟩ =>
    mem_of_superset (hK.isOpen.mem_nhds ht) fun s hs => ⟨γ, K, hK, hs, hγ, h⟩
  refine ⟨⟨hO, ordConnected_of_uIcc_subset_left (x := 0) fun t ⟨γ, K, hK, ht, hγ, h⟩ s hs =>
    ⟨γ, K, hK, hK.ord.uIcc_subset hK.zero ht hs, hγ, h⟩, h0⟩, ?_, ?_⟩
  · obtain ⟨γ, K, hK, ht, hγ, rfl⟩ := h0
    exact ((glue hX hK hγ).2 ht).symm
  · rintro t ⟨γ, K, hK, ht, hγ, rfl⟩
    have h := (glue hX hK hγ).2
    have h1 := (hγ t ht).hasMFDerivAt (hK.isOpen.mem_nhds ht)
    rw [h ht] at h1
    refine (h1.congr_of_eventuallyEq ?_).hasMFDerivWithinAt
    filter_upwards [hK.isOpen.mem_nhds ht] with s hs using (h hs).symm

/-! ### Step 2: the rule for adding times -/

lemma add_sub (hX : Smooth I X) {p : M} {t : ℝ} (ht : t ∈ J X p) :
    ∀ s, s + t ∈ J X p → s ∈ J X (φ X t p) ∧ φ X s (φ X t p) = φ X (s + t) p := by
  obtain ⟨hJ, -, hc⟩ := maximal hX p
  have hK : Interval {s | s + t ∈ J X p} := by
    refine ⟨hJ.isOpen.preimage (by fun_prop : Continuous fun s : ℝ => s + t), ⟨?_⟩, by simpa⟩
    intro a ha b hb s hs
    exact hJ.ord.out ha hb ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := glue hX hK (hc.comp_add t)
  simp only [comp_apply, zero_add] at h
  exact fun s hs => ⟨h.1 hs, (h.2 hs).symm⟩

/-- The claim (b). -/
theorem group_law (hX : Smooth I X) {p : M} {t : ℝ} (ht : t ∈ J X p) :
    J X (φ X t p) = {s | s + t ∈ J X p} ∧
      ∀ s ∈ J X (φ X t p), φ X s (φ X t p) = φ X (s + t) p := by
  obtain ⟨hJ, h0, -⟩ := maximal hX p
  -- `-t ∈ J_q` and `φ_{-t}(q) = p`
  obtain ⟨h1, h2⟩ := add_sub hX ht (-t) (by simpa using hJ.zero)
  rw [neg_add_cancel, h0] at h2
  have h3 : ∀ s ∈ J X (φ X t p), s + t ∈ J X p := fun s hs => by
    have := (add_sub hX h1 (s + t) (by simpa using hs)).1
    rwa [h2] at this
  exact ⟨Subset.antisymm h3 fun s hs => (add_sub hX ht s hs).1,
    fun s hs => (add_sub hX ht s (h3 s hs)).2⟩

/-! ### The field `-X` -/

lemma neg_smooth (hX : Smooth I X) : Smooth I (-X) := ContMDiff.neg_section hX

lemma neg_curve (hX : Smooth I X) (p : M) :
    ∀ t, -t ∈ J X p → t ∈ J (-X) p ∧ φ (-X) t p = φ X (-t) p := by
  obtain ⟨hJ, h0, hc⟩ := maximal hX p
  have h := hc.comp_mul (-1)
  rw [neg_one_smul] at h
  have hK : Interval {t : ℝ | t * -1 ∈ J X p} := by
    refine ⟨hJ.isOpen.preimage (by fun_prop : Continuous fun s : ℝ => s * -1), ⟨?_⟩, by simpa using
      hJ.zero⟩
    intro a ha b hb s hs
    exact hJ.ord.out hb ha ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := glue (neg_smooth hX) hK h
  simp only [comp_apply, mul_neg_one, neg_zero, h0] at h1
  exact fun t ht => ⟨h1.1 ht, (h1.2 ht).symm⟩

/-- The flow of `-X` is `φ_{-t}`. -/
lemma neg_flow (hX : Smooth I X) (p : M) (t : ℝ) :
    (t ∈ J (-X) p ↔ -t ∈ J X p) ∧ φ (-X) t p = φ X (-t) p := by
  have h : t ∈ J (-X) p ↔ -t ∈ J X p := ⟨fun h => by
    have := (neg_curve (neg_smooth hX) p (-t) (by simpa using h)).1
    rwa [neg_neg] at this, fun h => (neg_curve hX p t h).1⟩
  refine ⟨h, ?_⟩
  by_cases ht : -t ∈ J X p
  · exact (neg_curve hX p t ht).2
  · rw [φ, φ, dite_eq_right ht, dite_eq_right (h.not.2 ht)]

/-! ### Step 3: smoothness -/

/-- The flow is defined near `z` and smooth at `z`. -/
def Good (X : (x : M) → TangentSpace I x) (z : ℝ × M) : Prop :=
  D X ∈ 𝓝 z ∧ ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ X z.1 z.2) z

/-- If the flow is good at `(t₁, p)` and at `(t - t₁, φ_{t₁}(p))`, it is good at `(t, p)`. -/
lemma Good.add (hX : Smooth I X) {t t₁ : ℝ} {p : M} (h1 : Good X (t₁, p))
    (h2 : Good X (t - t₁, φ X t₁ p)) : Good X (t, p) := by
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun z : ℝ × M => (t₁, z.2) :=
    contMDiff_const.prodMk contMDiff_snd
  -- `x ↦ φ_{t₁}(x)` near `p`, and the pair `(t - t₁, φ_{t₁}(x))`
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ X t₁ z.2) (t, p) :=
    ContMDiffAt.comp (t, p) (g := fun z : ℝ × M => φ X z.1 z.2) (f := fun z : ℝ × M => (t₁, z.2))
      h1.2 hi.contMDiffAt
  have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × M => (z.1 - t₁, φ X t₁ z.2)) (t, p) := by
    refine ContMDiffAt.prodMk (ContMDiffAt.comp (t, p) (g := fun s : ℝ => s - t₁)
      (f := fun z : ℝ × M => z.1) ?_ contMDiffAt_fst) h3
    exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  -- the rule for adding times holds near `(t, p)`
  have h5 : ∀ᶠ z in 𝓝 (t, p), z ∈ D X ∧ φ X (z.1 - t₁) (φ X t₁ z.2) = φ X z.1 z.2 := by
    filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds h1.1,
      h4.continuousAt.preimage_mem_nhds h2.1] with z a b
    obtain ⟨g1, g2⟩ := group_law hX (p := z.2) (t := t₁) a
    have b' : z.1 - t₁ ∈ J X (φ X t₁ z.2) := b
    have g3 := g2 _ b'
    rw [g1] at b'
    simp only [mem_ofPred_eq, sub_add_cancel] at b' g3
    exact ⟨b', g3⟩
  refine ⟨h5.mono fun _ h => h.1, ?_⟩
  exact (ContMDiffAt.comp (t, p) (g := fun z : ℝ × M => φ X z.1 z.2)
    (f := fun z : ℝ × M => (z.1 - t₁, φ X t₁ z.2)) h2.2 h4).congr_of_eventuallyEq
      (h5.mono fun _ h => h.2.symm)

lemma local_good (hX : Smooth I X) (q : M) : ∃ ε > 0, ∃ V : Set M, IsOpen V ∧ q ∈ V ∧
    ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ V, Good X (t, x) := by
  obtain ⟨ε, hε, V, hV, hq, h⟩ := local_flow hX q
  exact ⟨ε, hε, V, hV, hq, fun t ht x hx => ⟨mem_of_superset
    ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hx⟩) fun z hz => (h z hz).1, (h _ ⟨ht, hx⟩).2⟩⟩

lemma good_pos (hX : Smooth I X) {p : M} {t : ℝ} (ht : t ∈ J X p) (h0 : 0 ≤ t) : Good X (t, p) := by
  obtain ⟨hJ, hp, hc⟩ := maximal hX p
  by_contra hbad
  -- the infimum of the bad times
  let N := {s | s ∈ Icc 0 t ∧ ¬ Good X (s, p)}
  have hN : N.Nonempty := ⟨t, ⟨h0, le_rfl⟩, hbad⟩
  have hNb : BddBelow N := ⟨0, fun s hs => hs.1.1⟩
  set r := sInf N
  have hr0 : 0 ≤ r := le_csInf hN fun s hs => hs.1.1
  have hrt : r ≤ t := csInf_le hNb ⟨⟨h0, le_rfl⟩, hbad⟩
  have hr : r ∈ J X p := hJ.ord.out hJ.zero ht ⟨hr0, hrt⟩
  have hgood : ∀ s, 0 ≤ s → s < r → Good X (s, p) := fun s h1 h2 => by
    by_contra h; exact absurd (csInf_le hNb ⟨⟨h1, h2.le.trans hrt⟩, h⟩) (not_le.2 h2)
  obtain ⟨ε, hε, V, hV, hq, hloc⟩ := local_good hX (φ X r p)
  -- a good time `t₁ ≤ r` close to `r` with `φ_{t₁}(p) ∈ V`
  obtain ⟨t₁, h1, h2, h3, h4⟩ : ∃ t₁, t₁ ≤ r ∧ r - ε / 2 < t₁ ∧ φ X t₁ p ∈ V ∧ Good X (t₁, p) := by
    rcases hr0.eq_or_lt with h | h
    · refine ⟨r, le_rfl, by linarith, hq, ?_⟩
      rw [← h] at hq ⊢
      rw [hp] at hq
      exact hloc 0 ⟨by linarith, hε⟩ p hq
    · have hcont : ContinuousAt (φ X · p) r :=
        ((hc r hr).hasMFDerivAt (hJ.isOpen.mem_nhds hr)).continuousAt
      obtain ⟨a, ha, hb⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (show r - 1 < r by linarith)).1
        (mem_nhdsWithin_of_mem_nhds (hcont.preimage_mem_nhds (hV.mem_nhds hq)))
      obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (max_lt ha h) (show r - ε / 2 < r by linarith))
      simp only [max_lt_iff] at hs
      exact ⟨s, hs'.le, hs.2, hb ⟨hs.1.1, hs'.le⟩, hgood s hs.1.2.le hs'⟩
  -- so all times before `r + ε/2` are good
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt hN (show r < r + ε / 2 by linarith)
  have hrs : r ≤ s := csInf_le hNb hs
  exact hs.2 (h4.add hX (hloc _ ⟨by linarith, by linarith⟩ _ h3))

lemma good (hX : Smooth I X) {z : ℝ × M} (hz : z ∈ D X) : Good X z := by
  obtain ⟨t, p⟩ := z
  rcases le_total 0 t with h | h
  · exact good_pos hX hz h
  · -- negative times: the field `-X`
    have hg := good_pos (neg_smooth hX) (p := p) (t := -t)
      ((neg_flow hX p (-t)).1.2 (by rw [neg_neg]; exact hz)) (by linarith)
    have hi : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun z : ℝ × M => (-z.1, z.2) :=
      (ContMDiff.comp (g := fun s : ℝ => -s) contDiff_neg.contMDiff contMDiff_fst).prodMk
        contMDiff_snd
    refine ⟨mem_of_superset (hi.continuous.continuousAt.preimage_mem_nhds hg.1) fun w hw => ?_, ?_⟩
    · have := (neg_flow hX w.2 (-w.1)).1.1 hw
      rwa [neg_neg] at this
    · refine (ContMDiffAt.comp (t, p) (g := fun z : ℝ × M => φ (-X) z.1 z.2)
        (f := fun z : ℝ × M => (-z.1, z.2)) hg.2 hi.contMDiffAt).congr_of_eventuallyEq
          (.of_forall fun w => ?_)
      show φ X w.1 w.2 = φ (-X) (-w.1) w.2
      rw [(neg_flow hX w.2 (-w.1)).2, neg_neg]

/-- The claim (c). -/
theorem smooth (hX : Smooth I X) : IsOpen (D X) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ X z.1 z.2) (D X) :=
  ⟨isOpen_iff_mem_nhds.2 fun _ hz => (good hX hz).1, fun _ hz => (good hX hz).2.contMDiffWithinAt⟩

/-! ### Step 4: leaving compact sets -/

/-- The points of a compact set have a common time of existence. -/
lemma common_time (hX : Smooth I X) {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ q ∈ K, Ioo (-ε) ε ⊆ J X q := by
  refine hK.induction_on (p := fun S => ∃ ε > 0, ∀ q ∈ S, Ioo (-ε) ε ⊆ J X q)
    ⟨1, one_pos, by simp⟩ (fun S T h ⟨ε, h1, h2⟩ => ⟨ε, h1, fun q hq => h2 q (h hq)⟩)
    (fun S T ⟨ε, h1, h2⟩ ⟨δ, h3, h4⟩ => ⟨min ε δ, lt_min h1 h3, ?_⟩) fun q _ => ?_
  · rintro q (hq | hq) t ht
    · exact h2 q hq ⟨by linarith [ht.1, min_le_left ε δ], ht.2.trans_le (min_le_left _ _)⟩
    · exact h4 q hq ⟨by linarith [ht.1, min_le_right ε δ], ht.2.trans_le (min_le_right _ _)⟩
  · obtain ⟨A, hA, V, hV, h⟩ := mem_nhds_prod_iff.1
      ((smooth hX).1.mem_nhds (show ((0 : ℝ), q) ∈ D X from (maximal hX q).1.zero))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hA
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hb
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, ε, hε, fun x hx t ht =>
      h (show (t, x) ∈ A ×ˢ V from ⟨hb ht, hx⟩)⟩

/-- The claim (d) for the right end. -/
theorem escape (hX : Smooth I X) {p : M} {b : ℝ} (hb : IsLUB (J X p) b) {K : Set M}
    (hK : IsCompact K) : ∃ t ∈ Ico 0 b, φ X t p ∉ K := by
  by_contra! hc
  obtain ⟨hJ, -, -⟩ := maximal hX p
  have hb0 : 0 < b := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hJ.isOpen.mem_nhds hJ.zero)
    have : ε / 2 ∈ J X p := h (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    linarith [hb.1 this]
  obtain ⟨ε, hε, h⟩ := common_time hX hK
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hb0 (show b - ε / 2 < b by linarith))
  rw [max_lt_iff] at ht
  have htJ : t ∈ J X p := by
    obtain ⟨s, hs, hs'⟩ := hb.exists_between ht'
    exact hJ.ord.out hJ.zero hs ⟨ht.1.le, hs'.1.le⟩
  have h1 := h _ (hc t ⟨ht.1.le, ht'⟩) (show ε / 2 ∈ Ioo (-ε) ε by constructor <;> linarith)
  rw [(group_law hX htJ).1] at h1
  linarith [hb.1 h1]

/-- The claim (d) for the left end. -/
theorem escape_left (hX : Smooth I X) {p : M} {a : ℝ} (ha : IsGLB (J X p) a) {K : Set M}
    (hK : IsCompact K) : ∃ t ∈ Ioc a 0, φ X t p ∉ K := by
  have h : IsLUB (J (-X) p) (-a) := by
    refine ⟨fun t ht => ?_, fun u hu => ?_⟩
    · linarith [ha.1 ((neg_flow hX p t).1.1 ht)]
    · have : -u ≤ a := ha.2 fun t ht => by
        linarith [hu ((neg_flow hX p (-t)).1.2 (by simpa using ht))]
      linarith
  obtain ⟨t, ht, h1⟩ := escape (neg_smooth hX) h hK
  rw [(neg_flow hX p t).2] at h1
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h1⟩

/-! ### Step 5: complete fields -/

lemma complete (hX : Smooth I X) {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, X x = 0) (p : M) :
    J X p = univ := by
  obtain ⟨hJ, h0, hc⟩ := maximal hX p
  have hconst : ∀ q : M, X q = 0 → J X q = univ ∧ ∀ t, φ X t q = q := fun q hq => by
    have := glue hX (γ := fun _ => q) ⟨isOpen_univ, ordConnected_univ, mem_univ 0⟩
      ((isMIntegralCurve_const hq).isMIntegralCurveOn univ)
    exact ⟨univ_subset_iff.1 this.1, fun t => (this.2 (mem_univ t)).symm⟩
  by_cases hp : X p = 0
  · exact (hconst p hp).1
  -- the curve never meets a zero of `X`, so it stays in `K`
  have hin : ∀ t ∈ J X p, φ X t p ∈ K := by
    intro t ht
    by_contra hn
    obtain ⟨g1, g2⟩ := hconst _ (h _ hn)
    have h1 := (group_law hX ht).2 (-t) (by rw [g1]; trivial)
    rw [g2, neg_add_cancel, h0] at h1
    exact hp (h1 ▸ h _ hn)
  have hup : ¬ BddAbove (J X p) := fun hb => by
    obtain ⟨t, ht, hn⟩ := escape hX (isLUB_csSup ⟨0, hJ.zero⟩ hb) hK
    obtain ⟨s, hs, hs'⟩ := (isLUB_csSup ⟨0, hJ.zero⟩ hb).exists_between ht.2
    exact hn (hin t (hJ.ord.out hJ.zero hs ⟨ht.1, hs'.1.le⟩))
  have hdown : ¬ BddBelow (J X p) := fun hb => by
    obtain ⟨t, ht, hn⟩ := escape_left hX (isGLB_csInf ⟨0, hJ.zero⟩ hb) hK
    obtain ⟨s, hs, hs'⟩ := (isGLB_csInf ⟨0, hJ.zero⟩ hb).exists_between ht.1
    exact hn (hin t (hJ.ord.out hs hJ.zero ⟨hs'.2.le, ht.2⟩))
  refine eq_univ_of_forall fun t => ?_
  obtain ⟨b, hb, hb'⟩ := not_bddAbove_iff.1 hup t
  obtain ⟨a, ha, ha'⟩ := not_bddBelow_iff.1 hdown t
  exact hJ.ord.out ha hb ⟨ha'.le, hb'.le⟩

/-- The claim (e). -/
theorem complete_diffeo (hX : Smooth I X) {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, X x = 0) :
    (∀ p, J X p = univ) ∧
      ∀ t, ∃ Φ : Diffeomorph I I M M ∞, ⇑Φ = φ X t ∧ ⇑Φ.symm = φ X (-t) := by
  have hJ := complete hX hK h
  have hs : ∀ t, ContMDiff I I ∞ (φ X t) := fun t x =>
    ContMDiffAt.comp x (g := fun z : ℝ × M => φ X z.1 z.2) (f := fun x : M => (t, x))
      (good hX (show (t, x) ∈ D X by simp [D, hJ])).2
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hi : ∀ t x, φ X (-t) (φ X t x) = x := fun t x => by
    rw [(group_law hX (show t ∈ J X x by simp [hJ])).2 _ (by simp [hJ]), neg_add_cancel,
      (maximal hX x).2.1]
  exact ⟨hJ, fun t => ⟨⟨⟨φ X t, φ X (-t), hi t, fun x => by simpa using hi (-t) x⟩, hs t, hs (-t)⟩,
    rfl, rfl⟩⟩

/-! ### The statement -/

/-- **`geo.manifolds.flow.proof`.** The flow of a smooth vector field `X` on a Hausdorff manifold
without boundary: (a) the longest integral curves `t ↦ φ_t(p)` on the open intervals `J_p`, (b) the
rule for adding times, (c) the open domain and the smoothness, (d) the escape from compact sets at a
finite end of `J_p`, (e) completeness if `X` is `0` outside a compact set. -/
theorem flow (hX : Smooth I X) :
    -- (a)
    (∀ p, Interval (J X p) ∧ IsMIntegralCurveOn (I := I) (φ X · p) X (J X p) ∧ φ X 0 p = p ∧
      ∀ γ K, Interval K → IsMIntegralCurveOn (I := I) γ X K → γ 0 = p →
        K ⊆ J X p ∧ EqOn γ (φ X · p) K) ∧
    -- (b)
    (∀ p, ∀ t ∈ J X p, J X (φ X t p) = {s | s + t ∈ J X p} ∧
      ∀ s ∈ J X (φ X t p), φ X s (φ X t p) = φ X (s + t) p) ∧
    -- (c)
    (IsOpen {z : ℝ × M | z.1 ∈ J X z.2} ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun z : ℝ × M => φ X z.1 z.2) {z : ℝ × M | z.1 ∈ J X z.2}) ∧
    -- (d)
    (∀ p, ∀ K : Set M, IsCompact K →
      (∀ b, IsLUB (J X p) b → ¬ ∀ t ∈ Ico 0 b, φ X t p ∈ K) ∧
      ∀ a, IsGLB (J X p) a → ¬ ∀ t ∈ Ioc a 0, φ X t p ∈ K) ∧
    -- (e)
    ((∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, X x = 0) → (∀ p, J X p = univ) ∧
      ∀ t, ∃ Φ : Diffeomorph I I M M ∞, ⇑Φ = φ X t ∧ ⇑Φ.symm = φ X (-t)) := by
  refine ⟨fun p => ⟨(maximal hX p).1, (maximal hX p).2.2, (maximal hX p).2.1, ?_⟩,
    fun p t ht => group_law hX ht, smooth hX, fun p K hK => ⟨fun b hb h => ?_, fun a ha h => ?_⟩,
    fun ⟨K, hK, h⟩ => complete_diffeo hX hK h⟩
  · rintro γ K hK hγ rfl; exact glue hX hK hγ
  · obtain ⟨t, ht, hn⟩ := escape hX hb hK; exact hn (h t ht)
  · obtain ⟨t, ht, hn⟩ := escape_left hX ha hK; exact hn (h t ht)

/-- The case of a compact manifold in (e). -/
theorem flow_compact [CompactSpace M] (hX : Smooth I X) : (∀ p, J X p = univ) ∧
    ∀ t, ∃ Φ : Diffeomorph I I M M ∞, ⇑Φ = φ X t ∧ ⇑Φ.symm = φ X (-t) :=
  complete_diffeo hX isCompact_univ fun x hx => absurd (mem_univ x) hx

end Arche.Lessons.Manifolds.Flow
