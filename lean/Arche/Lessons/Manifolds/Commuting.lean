import Arche.Lessons.Manifolds.ChartFields
import TauCeti.Geometry.Manifold.Flow.Basic

/-! Flows commute exactly if the bracket vanishes. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function VectorField TauCeti
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields
namespace Arche.Lessons.Manifolds.Commuting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]

/-- A smooth vector field. -/
abbrev Smooth (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ p, SmoothAt I X p

variable {X Y : (x : M) → TangentSpace I x}

lemma Smooth.one (hX : Smooth I X) :
    ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M)) :=
  fun p => (hX p).of_le (by simp)

/-- The flow is smooth in time and start. -/
lemma flow_smooth (hX : Smooth I X) {z : ℝ × M} (hz : z ∈ flowDomain X) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => flowOf X p.1 p.2) z :=
  (contMDiffOn_flowOf (n := ⊤) le_top hX).contMDiffAt
    ((isOpen_flowDomain hX.one).mem_nhds hz)

/-- The flow of `X` in the chart `φ`. -/
def Fl (φ : Chart I M E) (X : (x : M) → TangentSpace I x) (z : ℝ × E) : E :=
  φ (flowOf X z.1 (φ.symm z.2))

lemma Fl_smooth (φ : Chart I M E) (hX : Smooth I X) {t : ℝ} {x : M} (hx : x ∈ φ.source)
    (hd : (t, x) ∈ flowDomain X) (ht : flowOf X t x ∈ φ.source) :
    ContDiffAt ℝ ∞ (Fl φ X) (t, φ x) := by
  have hl : φ.symm (φ x) = x := φ.left_inv hx
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × E => (z.1, φ.symm z.2)) (t, φ x) :=
    contDiffAt_fst.contMDiffAt.prodMk
      (ContMDiffAt.comp (t, φ x) (g := φ.symm) (φ.symm.contMDiffOn.contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))) contDiffAt_snd.contMDiffAt)
  have h2 := ContMDiffAt.comp (t, φ x) (g := fun p : ℝ × M => flowOf X p.1 p.2)
    (by dsimp only; rw [hl]; exact flow_smooth hX hd) h1
  have h3 := ContMDiffAt.comp (t, φ x) (g := φ)
    (by dsimp only [comp_apply]; rw [hl]
        exact φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds ht)) h2
  exact h3.contDiffAt

/-- In the chart the flow solves the equation given by the field. -/
lemma Fl_time (φ : Chart I M E) (hX : Smooth I X) {t : ℝ} {x : M}
    (hd : (t, x) ∈ flowDomain X) (ht : flowOf X t x ∈ φ.source) :
    HasDerivAt (fun s => φ (flowOf X s x)) (loc φ X (φ (flowOf X t x))) t := by
  have h := hasDerivAt_comp_flowOf hX.one hd (φ.mdifferentiableAt (by simp) ht)
  have hl : φ.symm (φ (flowOf X t x)) = flowOf X t x := φ.left_inv ht
  unfold loc
  rw [hl]
  exact h

lemma Fl_apply (φ : Chart I M E) {x : M} (hx : x ∈ φ.source) (t : ℝ) :
    Fl φ X (t, φ x) = φ (flowOf X t x) := by
  have hl : φ.symm (φ x) = x := φ.left_inv hx
  unfold Fl; rw [hl]

/-- The derivative of the flow in the chart in the time direction. -/
lemma Fl_ode (φ : Chart I M E) (hX : Smooth I X) {t : ℝ} {x : M} (hx : x ∈ φ.source)
    (hd : (t, x) ∈ flowDomain X) (ht : flowOf X t x ∈ φ.source) :
    fderiv ℝ (Fl φ X) (t, φ x) (1, 0) = loc φ X (Fl φ X (t, φ x)) := by
  have hl : φ.symm (φ x) = x := φ.left_inv hx
  have h1 := ((Fl_smooth φ hX hx hd ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (φ x)))
  have h2 := Fl_time φ hX hd ht
  have h3 : (Fl φ X ∘ fun s => (id s, φ x)) = fun s => φ (flowOf X s x) := by
    ext s; exact Fl_apply φ hx s
  rw [h3] at h1
  rw [Fl_apply φ hx]
  exact h1.unique h2

/-- Step 1. If `[X, Y] = 0` along the curve `τ ↦ φ_τ(x)`, `|τ| < ε`, which stays in one chart,
then `Dφ_t(x) Y(x) = Y(φ_t(x))`. -/
theorem carried (hX : Smooth I X) (hY : Smooth I Y) (φ : Chart I M E) {x : M} {ε : ℝ}
    (hd : ∀ τ ∈ Ioo (-ε) ε, (τ, x) ∈ flowDomain X)
    (hs : ∀ τ ∈ Ioo (-ε) ε, flowOf X τ x ∈ φ.source)
    (hb : ∀ τ ∈ Ioo (-ε) ε, mlieBracket I X Y (flowOf X τ x) = 0) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    mfderiv I I (flowOf X t) x (Y x) = Y (flowOf X t x) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith [ht.1, ht.2]
  have hx : x ∈ φ.source := by have := hs 0 h0; rwa [flowOf_zero] at this
  have hl : φ.symm (φ x) = x := φ.left_inv hx
  let f := loc φ X
  let g := loc φ Y
  let y : ℝ → E := fun τ => Fl φ X (τ, φ x)
  -- `M(t) = Dφ_t(x)` and its equation `M' = DX(φ_t(x)) M`
  let N : ℝ → E →L[ℝ] E := fun τ => (fderiv ℝ (Fl φ X) (τ, φ x)).comp (.inr ℝ ℝ E)
  have hy : ∀ τ, y τ = φ (flowOf X τ x) := fun τ => Fl_apply φ hx τ
  have hyt : ∀ τ ∈ Ioo (-ε) ε, y τ ∈ φ.target := fun τ h => by
    rw [hy]; exact φ.map_source (hs τ h)
  have hyl : ∀ τ ∈ Ioo (-ε) ε, φ.symm (y τ) = flowOf X τ x := fun τ h => by
    rw [hy]; exact φ.left_inv (hs τ h)
  have hf : ∀ τ ∈ Ioo (-ε) ε, DifferentiableAt ℝ f (y τ) := fun τ h =>
    (loc_smooth φ (hyt τ h) (hX _)).differentiableAt (by simp)
  have hg : ∀ τ ∈ Ioo (-ε) ε, DifferentiableAt ℝ g (y τ) := fun τ h =>
    (loc_smooth φ (hyt τ h) (hY _)).differentiableAt (by simp)
  have hN : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt N ((fderiv ℝ f (y τ)).comp (N τ)) τ := by
    intro τ h
    refine variation ((Fl_smooth φ hX hx (hd τ h) (hs τ h)).of_le (by simp)) (hf τ h) ?_
    have hsym : ContinuousAt (fun z : ℝ × E => (z.1, φ.symm z.2)) (τ, φ x) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := φ.symm)
        (φ.symm.contMDiffOn.contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source hx))).continuousAt continuousAt_snd)
    have e1 : ∀ᶠ z in 𝓝 (τ, φ x), (z.1, φ.symm z.2) ∈ flowDomain X ∧
        flowOf X z.1 (φ.symm z.2) ∈ φ.source :=
      hsym.preimage_mem_nhds ((isOpen_setOf_mem_flowDomain_and_flowOf_mem hX.one
        φ.open_source).mem_nhds (by rw [hl]; exact ⟨hd τ h, hs τ h⟩))
    have e2 : ∀ᶠ z : ℝ × E in 𝓝 (τ, φ x), z.2 ∈ φ.target :=
      continuousAt_snd.preimage_mem_nhds (φ.open_target.mem_nhds (φ.map_source hx))
    filter_upwards [e1, e2] with z h1 h2
    have := Fl_ode φ hX (mem_source φ h2) h1.1 h1.2
    rw [right_inv φ h2] at this
    exact this
  -- `N τ` is the derivative of `φ_τ` in the chart
  have hNd : ∀ τ ∈ Ioo (-ε) ε, ∀ v : E,
      N τ (d φ x v) = d φ (flowOf X τ x) (mfderiv I I (flowOf X τ) x v) := by
    intro τ h v
    have h1 := ((Fl_smooth φ hX hx (hd τ h) (hs τ h)).differentiableAt (by simp)).hasFDerivAt.comp
      (φ x) ((hasFDerivAt_const τ (φ x)).prodMk (hasFDerivAt_id (φ x)))
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun u => Fl φ X (τ, u)) (φ x) (N τ) := by
      refine h1.hasMFDerivAt.congr_mfderiv ?_
      ext w
      rfl
    have h3 := h2.comp x (φ.mdifferentiableAt (by simp) hx).hasMFDerivAt
    have h4 := (φ.mdifferentiableAt (by simp) (hs τ h)).hasMFDerivAt.comp x
      (mdifferentiableAt_flowOf_apply hX.one (hd τ h)).hasMFDerivAt
    have h5 : ((fun u => Fl φ X (τ, u)) ∘ φ) =ᶠ[𝓝 x] φ ∘ flowOf X τ := by
      filter_upwards [φ.open_source.mem_nhds hx] with z hz
      have : φ.symm (φ z) = z := φ.left_inv hz
      exact Fl_apply φ hz τ
    exact DFunLike.congr_fun (hasMFDerivAt_unique (h3.congr_of_eventuallyEq h5.symm) h4) v
  -- it is invertible, since `φ_{-τ}` is the inverse of `φ_τ`
  have hu : ∀ τ ∈ Ioo (-ε) ε, IsUnit (N τ) := by
    intro τ h
    have hi : Injective (N τ) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨v, rfl⟩ : ∃ v, d φ x v = w := ⟨e φ (φ x) w, by
        have := d_e φ (φ.map_source hx) w
        rwa [show φ.symm (φ x) = x from hl] at this⟩
      rw [hNd τ h] at hw
      have h1 := d_inj φ (hs τ h) (hw.trans (map_zero _).symm)
      have h2 := (bijective_mfderiv_flowOf hX.one (hd τ h)).1 (h1.trans (map_zero _).symm)
      exact (congrArg (d φ x) h2).trans (map_zero _)
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hi, LinearMap.injective_iff_surjective (f := (N τ : E →ₗ[ℝ] E)).1 hi⟩
  -- the bracket in the chart
  have hbr : ∀ τ ∈ Ioo (-ε) ε, fderiv ℝ g (y τ) (f (y τ)) - fderiv ℝ f (y τ) (g (y τ)) = 0 := by
    intro τ h
    have h1 := loc_bracket φ (X := X) (Y := Y) (hyt τ h) (hX _) (hY _)
    rw [lieBracket_eq] at h1
    rw [← show _ = fderiv ℝ g (y τ) (f (y τ)) - fderiv ℝ f (y τ) (g (y τ)) from h1]
    unfold loc
    rw [show φ.symm (y τ) = flowOf X τ x from hyl τ h, hb τ h]
    exact map_zero _
  -- `w = M⁻¹ Y(φ_t(x))` is constant
  let w : ℝ → E := fun τ => Ring.inverse (N τ) (g (y τ))
  have hw : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt w 0 τ := by
    intro τ h
    obtain ⟨U, hU⟩ := hu τ h
    have hi : HasDerivAt (fun τ => Ring.inverse (N τ))
        (-(↑U⁻¹ * ((fderiv ℝ f (y τ)).comp (N τ)) * ↑U⁻¹)) τ := by
      have := (hU ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) U :
        HasFDerivAt Ring.inverse _ (N τ)).comp_hasDerivAt τ (hN τ h)
      exact this.congr_deriv (by simp)
    have hyd : HasDerivAt y (f (y τ)) τ := by
      have := Fl_time φ hX (hd τ h) (hs τ h)
      rw [← hy τ] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall hy)
    have hgd := (hg τ h).hasFDerivAt.comp_hasDerivAt τ hyd
    refine (hi.clm_apply hgd).congr_deriv ?_
    have c1 : ((fderiv ℝ f (y τ)).comp (N τ)) * (↑U⁻¹ : E →L[ℝ] E) = fderiv ℝ f (y τ) := by
      rw [← hU]; change fderiv ℝ f (y τ) * ↑U * ↑U⁻¹ = _
      rw [mul_assoc, Units.mul_inv, mul_one]
    have c2 : Ring.inverse (N τ) = ↑U⁻¹ := by rw [← hU, Ring.inverse_unit]
    rw [mul_assoc, c1, c2]
    change -(↑U⁻¹ : E →L[ℝ] E) (fderiv ℝ f (y τ) (g (y τ))) +
      (↑U⁻¹ : E →L[ℝ] E) (fderiv ℝ g (y τ) (f (y τ))) = 0
    rw [neg_add_eq_sub, ← map_sub, hbr τ h, map_zero]
  have hwc : w t = w 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ h => (hw τ h).differentiableAt.differentiableWithinAt) (fun τ h => (hw τ h).deriv) ht h0
  have hN0 : N 0 = 1 := by
    ext v
    have h1 := (hNd 0 h0 (e φ (φ x) v)).trans (congrArg (d φ (flowOf X 0 x))
      (mfderiv_flowOf_zero_apply_eq_self X x _))
    have h2 : d φ x (e φ (φ x) v) = v := by
      have := d_e φ (φ.map_source hx) v
      rwa [show φ.symm (φ x) = x from hl] at this
    rw [h2, flowOf_zero, h2] at h1
    exact h1
  have hy0 : y 0 = φ x := by rw [hy, flowOf_zero]
  have hw0 : w 0 = g (φ x) := by simp only [w, hN0, hy0]; simp
  have key : g (y t) = N t (g (φ x)) := by
    rw [← hw0, ← hwc]
    change g (y t) = (N t * Ring.inverse (N t)) (g (y t))
    rw [Ring.mul_inverse_cancel _ (hu t ht)]; rfl
  have hgx : g (φ x) = d φ x (Y x) := loc_apply φ Y hx
  have hgt : g (y t) = d φ (flowOf X t x) (Y (flowOf X t x)) := by
    rw [hy]; exact loc_apply φ Y (hs t ht)
  rw [hgx, hgt] at key
  replace key := key.trans (hNd t ht _)
  exact (d_inj φ (hs t ht) key).symm

/-- Near `p` and for small times both orders are defined and stay in a given neighbourhood. -/
lemma small_times (hX : Smooth I X) (hY : Smooth I Y) (p : M) {K : Set M} (hK : IsOpen K)
    (hp : p ∈ K) : ∃ W ∈ 𝓝 p, ∃ ε > 0, ∀ q ∈ W, ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      ((s, q) ∈ flowDomain Y ∧ flowOf Y s q ∈ K) ∧
      ((t, flowOf Y s q) ∈ flowDomain X ∧ flowOf X t (flowOf Y s q) ∈ K) := by
  let A : Set (ℝ × M) := {z | z ∈ flowDomain X ∧ flowOf X z.1 z.2 ∈ K}
  have hA : IsOpen A := isOpen_setOf_mem_flowDomain_and_flowOf_mem hX.one hK
  have h0 : ∀ q, ((0 : ℝ), q) ∈ flowDomain Y := fun q => mem_flowDomain_zero (hY.one q)
  have hB : ∀ᶠ z : ℝ × ℝ × M in 𝓝 (0, 0, p), ((z.1, z.2.2) ∈ flowDomain Y ∧
      flowOf Y z.1 z.2.2 ∈ K) ∧ (z.2.1, flowOf Y z.1 z.2.2) ∈ A := by
    have c1 : ContinuousAt (fun z : ℝ × ℝ × M => (z.1, z.2.2)) (0, 0, p) := by fun_prop
    have c2 : ContinuousAt (fun z : ℝ × ℝ × M => flowOf Y z.1 z.2.2) (0, 0, p) :=
      ContinuousAt.comp (x := ((0 : ℝ), (0 : ℝ), p)) (g := fun z : ℝ × M => flowOf Y z.1 z.2)
        (f := fun z : ℝ × ℝ × M => (z.1, z.2.2)) (flow_smooth hY (h0 p)).continuousAt c1
    refine Filter.Eventually.and (c1.preimage_mem_nhds
      ((isOpen_setOf_mem_flowDomain_and_flowOf_mem hY.one hK).mem_nhds
        ⟨h0 p, by rwa [flowOf_zero]⟩)) ?_
    refine (((continuous_fst.comp continuous_snd).continuousAt).prodMk c2).preimage_mem_nhds
      (hA.mem_nhds ?_)
    exact ⟨mem_flowDomain_zero (hX.one _), by simpa only [comp_apply, flowOf_zero] using hp⟩
  rw [nhds_prod_eq, nhds_prod_eq] at hB
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.eventually_prod_iff.1 hB
  obtain ⟨a, ha, W, hW, haW⟩ := Filter.eventually_prod_iff.1 hv
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (hu.and ha)
  refine ⟨{q | W q}, hW, ε, hε, fun q hq s hs t ht => ?_⟩
  have hb : ∀ r ∈ Ioo (-ε) ε, r ∈ Metric.ball (0 : ℝ) ε := fun r hr => by
    rw [Real.ball_eq_Ioo]; simpa using hr
  exact huv (h s (hb s hs)).1 (haW (h t (hb t ht)).2 hq)

/-- Steps 1 and 2. It is enough that `[X, Y] = 0` near `p`: the argument is local. -/
theorem commute_near (hX : Smooth I X) (hY : Smooth I Y) (p : M)
    (hb : ∀ᶠ q in 𝓝 p, mlieBracket I X Y q = 0) :
    ∃ W ∈ 𝓝 p, ∃ ε > 0, ∀ q ∈ W, ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      ((s, q) ∈ flowDomain Y ∧ (t, flowOf Y s q) ∈ flowDomain X) ∧
      ((t, q) ∈ flowDomain X ∧ (s, flowOf X t q) ∈ flowDomain Y) ∧
      flowOf X t (flowOf Y s q) = flowOf Y s (flowOf X t q) := by
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hb
  let φ := chart I p
  have hpK : p ∈ φ.source ∩ O := ⟨mem_chart p, hpO⟩
  have hK : IsOpen (φ.source ∩ O) := φ.open_source.inter hOo
  obtain ⟨W₁, hW₁, ε₁, hε₁, h₁⟩ := small_times hX hY p hK hpK
  obtain ⟨W₂, hW₂, ε₂, hε₂, h₂⟩ := small_times hY hX p hK hpK
  let ε := min ε₁ ε₂
  have i1 : ∀ r ∈ Ioo (-ε) ε, r ∈ Ioo (-ε₁) ε₁ := fun r hr =>
    ⟨by linarith [hr.1, min_le_left ε₁ ε₂], hr.2.trans_le (min_le_left _ _)⟩
  have i2 : ∀ r ∈ Ioo (-ε) ε, r ∈ Ioo (-ε₂) ε₂ := fun r hr =>
    ⟨by linarith [hr.1, min_le_right ε₁ ε₂], hr.2.trans_le (min_le_right _ _)⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := by
    have : 0 < ε := lt_min hε₁ hε₂
    constructor <;> linarith
  refine ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, ε, lt_min hε₁ hε₂, fun q hq s hs t ht => ?_⟩
  have a := fun s hs t ht => h₁ q hq.1 s (i1 s hs) t (i1 t ht)
  have b := fun t ht s hs => h₂ q hq.2 t (i2 t ht) s (i2 s hs)
  refine ⟨⟨(a s hs t ht).1.1, (a s hs t ht).2.1⟩, ⟨(b t ht s hs).1.1, (b t ht s hs).2.1⟩, ?_⟩
  -- `c(s) = φ_t(ψ_s(q))` is an integral curve of `Y`
  have hc : IsMIntegralCurveOn (fun s => flowOf X t (flowOf Y s q)) Y (Ioo (-ε) ε) := by
    intro s hs
    have h1 := (mdifferentiableAt_flowOf_apply hX.one (a s hs t ht).2.1).hasMFDerivAt.comp s
      (isMIntegralCurveAt_flowOf hY.one (a s hs t ht).1.1).hasMFDerivAt
    refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
    have h2 := carried hX hY φ (x := flowOf Y s q) (fun τ h => (a s hs τ h).2.1)
      (fun τ h => (a s hs τ h).2.2.1) (fun τ h => hO _ (a s hs τ h).2.2.2) ht
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    change mfderiv I I (flowOf X t) (flowOf Y s q) ((r • Y (flowOf Y s q) : E)) =
      (r • Y (flowOf X t (flowOf Y s q)) : E)
    exact (map_smul _ r _).trans (congrArg (fun v : E => r • v) h2)
  have hd : IsMIntegralCurveOn (fun s => flowOf Y s (flowOf X t q)) Y (Ioo (-ε) ε) :=
    (isMIntegralCurveOn_flowOf hY.one _).mono fun s hs => (b t ht s hs).2.1
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hY.one hc hd
    (by simp only [flowOf_zero]) hs

/-- Step 3. If the flows commute near `q`, then `[X, Y](q) = 0`. The function `h` of the prose is
the chart with values in `E`, that is, all coordinates at once. -/
theorem bracket_zero (hX : Smooth I X) (hY : Smooth I Y) (q : M) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      flowOf X t (flowOf Y s q) = flowOf Y s (flowOf X t q)) : mlieBracket I X Y q = 0 := by
  let h := chart I q
  have hq : q ∈ h.source := mem_chart q
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith
  let S : ℝ × ℝ → E := fun z => h (flowOf Y z.1 (flowOf X z.2 q))
  have zX : ∀ x, ((0 : ℝ), x) ∈ flowDomain X := fun x => mem_flowDomain_zero (hX.one x)
  have zY : ∀ x, ((0 : ℝ), x) ∈ flowDomain Y := fun x => mem_flowDomain_zero (hY.one x)
  have hS : ContDiffAt ℝ 2 S (0, 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × ℝ => (z.1, flowOf X z.2 q)) (0, 0) :=
      contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp ((0 : ℝ), (0 : ℝ))
        (g := fun p : ℝ × M => flowOf X p.1 p.2) (f := fun z : ℝ × ℝ => (z.2, q))
        (flow_smooth hX (zX q)) (contDiffAt_snd.contMDiffAt.prodMk contMDiffAt_const))
    have h2 := ContMDiffAt.comp ((0 : ℝ), (0 : ℝ)) (g := fun p : ℝ × M => flowOf Y p.1 p.2)
      (flow_smooth hY (zY _)) h1
    have h3 := ContMDiffAt.comp ((0 : ℝ), (0 : ℝ)) (g := h)
      (h.contMDiffOn.contMDiffAt (h.open_source.mem_nhds
        (by simpa only [comp_apply, flowOf_zero] using hq))) h2
    exact h3.contDiffAt.of_le (by simp)
  have dS : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), HasFDerivAt S (fderiv ℝ S z) z :=
    (hS.eventually (by simp)).mono fun z hz => (hz.differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) (0, 0)) (0, 0) :=
    ((hS.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hu : h q ∈ h.target := mem_target h hq
  have fx := (loc_smooth h hu (hX _)).differentiableAt (by simp)
  have fy := (loc_smooth h hu (hY _)).differentiableAt (by simp)
  -- the points move in the chart near time `0`
  have inX : ∀ᶠ t in 𝓝 (0 : ℝ), flowOf X t q ∈ h.source :=
    (isMIntegralCurveAt_flowOf hX.one (zX q)).hasMFDerivAt.continuousAt.preimage_mem_nhds
      (h.open_source.mem_nhds (by simpa only [flowOf_zero] using hq))
  have inY : ∀ᶠ t in 𝓝 (0 : ℝ), flowOf Y t q ∈ h.source :=
    (isMIntegralCurveAt_flowOf hY.one (zY q)).hasMFDerivAt.continuousAt.preimage_mem_nhds
      (h.open_source.mem_nhds (by simpa only [flowOf_zero] using hq))
  -- the first form: `∂H/∂s (0, t) = (Y h)(φ_t(q))`
  have p1 : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ S (0, t) (1, 0) = loc h Y (h (flowOf X t q)) := by
    have : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 (0, 0)) :=
      (Continuous.prodMk_right (0 : ℝ)).tendsto 0
    filter_upwards [this.eventually dS, inX] with t ht hin
    have e1 := ht.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ t))
    have e2 := Fl_time h hY (zY (flowOf X t q)) (by rwa [flowOf_zero])
    rw [flowOf_zero] at e2
    exact e1.unique e2
  -- the second form: `∂H/∂t (s, 0) = (X h)(ψ_s(q))`
  have p2 : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ S (s, 0) (0, 1) = loc h X (h (flowOf Y s q)) := by
    have : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (Continuous.prodMk_left (0 : ℝ)).tendsto 0
    filter_upwards [this.eventually dS, inY, isOpen_Ioo.mem_nhds h0] with s hs hin hsε
    have e1 := hs.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const _ s).prodMk (hasDerivAt_id (0 : ℝ)))
    have e2 := Fl_time h hX (zX (flowOf Y s q)) (by rwa [flowOf_zero])
    rw [flowOf_zero] at e2
    refine e1.unique (e2.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    exact congrArg h (hc s hsε t ht).symm
  -- the mixed derivatives
  have q1 : fderiv ℝ (fderiv ℝ S) (0, 0) (0, 1) (1, 0) =
      fderiv ℝ (loc h Y) (h q) (loc h X (h q)) := by
    have e1 := (d2.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasDerivAt_id (0 : ℝ)))).clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ)))
    have e2 := Fl_time h hX (zX q) (by rwa [flowOf_zero])
    rw [flowOf_zero] at e2
    have e3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := loc h Y)
      (by rw [flowOf_zero]; exact fy.hasFDerivAt) e2
    have e4 := e1.unique (e3.congr_of_eventuallyEq p1)
    simpa using e4
  have q2 : fderiv ℝ (fderiv ℝ S) (0, 0) (1, 0) (0, 1) =
      fderiv ℝ (loc h X) (h q) (loc h Y (h q)) := by
    have e1 := (d2.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, (0 : ℝ))) ((hasDerivAt_id (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))
    have e2 := Fl_time h hY (zY q) (by rwa [flowOf_zero])
    rw [flowOf_zero] at e2
    have e3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := loc h X)
      (by rw [flowOf_zero]; exact fx.hasFDerivAt) e2
    have e4 := e1.unique (e3.congr_of_eventuallyEq p2)
    simpa using e4
  have sym := (hS.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  rw [q1, q2] at sym
  have hb := loc_bracket h (X := X) (Y := Y) hu (hX _) (hY _)
  rw [lieBracket_eq] at hb
  have hb' : loc h (mlieBracket I X Y) (h q) = 0 := hb.trans (sub_eq_zero.2 sym)
  unfold loc at hb'
  rw [left_inv h hq] at hb'
  exact d_inj h hq (hb'.trans (map_zero _).symm)

/-- geo.manifolds.commuting.proof. Two smooth vector fields have bracket zero exactly if their
flows commute near each point for small times. -/
theorem commuting (hX : Smooth I X) (hY : Smooth I Y) :
    (∀ p, mlieBracket I X Y p = 0) ↔
      ∀ p, ∃ W ∈ 𝓝 p, ∃ ε > 0, ∀ q ∈ W, ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        ((s, q) ∈ flowDomain Y ∧ (t, flowOf Y s q) ∈ flowDomain X) ∧
        ((t, q) ∈ flowDomain X ∧ (s, flowOf X t q) ∈ flowDomain Y) ∧
        flowOf X t (flowOf Y s q) = flowOf Y s (flowOf X t q) := by
  refine ⟨fun h p => commute_near hX hY p (Eventually.of_forall h), fun h p => ?_⟩
  obtain ⟨W, hW, ε, hε, H⟩ := h p
  exact bracket_zero hX hY p hε fun s hs t ht => (H p (mem_of_mem_nhds hW) s hs t ht).2.2

end Arche.Lessons.Manifolds.Commuting
