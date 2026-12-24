import Arche.Lessons.GeoRiemannRoch.Generalised
import Arche.Lessons.GeoRiemannRoch.Weyl

/-! `geo.riemann-roch.poisson.proof`: Steps 3 and 4 and the theorem. Step 1 is in `Bound.lean`,
Step 2 in `Generalised.lean`; Weyl's lemma and a solution on a disc are in `Weyl.lean` and
`Potential.lean`. -/

open MeasureTheory Set Topology Filter Complex Laplacian InnerProductSpace
open scoped ContDiff Manifold ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Poisson
open Shared Integral Energy _root_.Arche.Lessons.GeoRiemannRoch.Bound

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (c : Cutoff X)

/-- What holds almost everywhere in a chart holds almost everywhere on the surface. -/
lemma ae_chart (e : Chart X) {O : Set ℂ} (sub : O ⊆ e.1.target) {P : X → Prop}
    (h : ∀ᵐ y, y ∈ O → P (e.1.symm y)) : ∀ᵐ t ∂(μ c), t ∈ e.1.symm '' O → P t := by
  let M := toMeasurable volume {y | ¬ (y ∈ O → P (e.1.symm y))}
  have mM : MeasurableSet M := measurableSet_toMeasurable _ _
  have nM : volume M = 0 := by rw [measure_toMeasurable]; exact h
  let A : Set X := Subtype.val '' ((e.1.source.domRestrict e.1) ⁻¹' M)
  have mA : MeasurableSet A := MeasurableSet.subtype_image e.1.open_source.measurableSet
    ((continuousOn_iff_continuous_domRestrict.1 e.1.continuousOn).measurable mM)
  have AS : A ⊆ e.1.source := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have nA : (μ c) A = 0 := by
    have k := chart_lint c e (measurable_one.indicator mA)
    rw [setLIntegral_indicator mA, inter_eq_left.2 AS] at k
    simp only [Pi.one_apply, setLIntegral_one] at k
    rw [k]
    have z : ∀ᵐ y ∂(volume.restrict e.1.target),
        ENNReal.ofReal (c.sden e y) * A.indicator 1 (e.1.symm y) = 0 := by
      rw [ae_restrict_iff' e.1.open_target.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 nM] with y hy ht
      rw [indicator_of_notMem, mul_zero]
      rintro ⟨x, hx, q⟩
      apply hy
      have : e.1 x.1 ∈ M := hx
      rwa [q, e.1.right_inv ht] at this
    rw [lintegral_congr_ae z, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 nA] with t ht hO
  obtain ⟨y, hy, rfl⟩ := hO
  by_contra hP
  refine ht ⟨⟨e.1.symm y, e.1.map_target (sub hy)⟩, ?_, rfl⟩
  change e.1 (e.1.symm y) ∈ M
  rw [e.1.right_inv (sub hy)]
  exact subset_toMeasurable _ _ (by simpa using ⟨hy, hP⟩)

/-- Smooth functions on discs that agree almost everywhere with one function fit together. -/
lemma glue {u : X → ℝ} (h : ∀ x : X, ∃ (e : Chart X) (z : ℂ) (δ : ℝ) (v : ℂ → ℝ), 0 < δ ∧
      e.1.symm z = x ∧ Metric.ball z δ ⊆ e.1.target ∧ ContDiff ℝ ∞ v ∧
      ∀ᵐ y, y ∈ Metric.ball z δ → u (e.1.symm y) = v y) :
    ∃ u' : X → ℝ, Smooth u' ∧ ∀ᵐ t ∂(μ c), u t = u' t := by
  choose e z δ v hδ hz sub sv hv using h
  let N : X → Set X := fun x => (e x).1.symm '' Metric.ball (z x) (δ x)
  have oN : ∀ x, IsOpen (N x) := fun x =>
    (e x).1.symm.isOpen_image_of_subset_source Metric.isOpen_ball (sub x)
  have mN : ∀ x, x ∈ N x := fun x => ⟨z x, Metric.mem_ball_self (hδ x), hz x⟩
  have NS : ∀ x, N x ⊆ (e x).1.source := by
    rintro x _ ⟨y, hy, rfl⟩; exact (e x).1.map_target (sub x hy)
  have ae : ∀ x, ∀ᵐ t ∂(μ c), t ∈ N x → u t = v x ((e x).1 t) := fun x => by
    refine ae_chart c (e x) (sub x) (P := fun t => u t = v x ((e x).1 t)) ?_
    filter_upwards [hv x] with y hy hb
    rw [hy hb, (e x).1.right_inv (sub x hb)]
  let u' : X → ℝ := fun x => v x (z x)
  have agree : ∀ x, ∀ t ∈ N x, u' t = v x ((e x).1 t) := by
    intro x t ht
    have oW : IsOpen (N x ∩ N t) := (oN x).inter (oN t)
    have cont : ∀ y, ContinuousOn (fun s => v y ((e y).1 s)) (N y) := fun y =>
      (sv y).continuous.comp_continuousOn ((e y).1.continuousOn.mono (NS y))
    have eq := Measure.eqOn_open_of_ae_eq (μ := μ c) (U := N x ∩ N t)
      (f := fun s => v x ((e x).1 s)) (g := fun s => v t ((e t).1 s)) (by
        rw [EventuallyEq, ae_restrict_iff' oW.measurableSet]
        filter_upwards [ae x, ae t] with s h1 h2 hs
        rw [← h1 hs.1, h2 hs.2]) oW ((cont x).mono inter_subset_left)
      ((cont t).mono inter_subset_right)
    have := eq ⟨ht, mN t⟩
    simp only at this
    rw [this]
    have q : (e t).1 t = z t := by
      have := (e t).1.right_inv (sub t (Metric.mem_ball_self (hδ t)))
      rwa [hz t] at this
    simp only [u', q]
  refine ⟨u', fun e' y hy => ContDiffAt.contDiffWithinAt ?_, ?_⟩
  · let t := e'.1.symm y
    have o : y ∈ ov e' (e t) := mem_ov.2 ⟨hy, NS t (mN t)⟩
    have s : ContDiffAt ℝ ∞ (v t ∘ tr e' (e t)) y := (sv t).contDiffAt.comp y
      ((tr_smooth e' (e t)).contDiffAt ((ov_open _ _).mem_nhds o))
    refine s.congr_of_eventuallyEq ?_
    filter_upwards [(e'.1.continuousAt_symm hy).eventually ((oN t).mem_nhds (mN t))] with s hs
    exact agree t _ hs
  · obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover N oN
      fun x _ => mem_iUnion.2 ⟨x, mN x⟩
    filter_upwards [(Finset.eventually_all T).2 fun x _ => ae x] with t ht
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hT (mem_univ t))
    rw [ht x hx h, agree x t h]

/-- **Step 3.** The generalised solution is smooth after a change on a set of measure zero. -/
theorem smooth_solution {u : X → ℝ} (iu : Integrable u (μ c)) (ρ : Form2 X ℝ)
    (weak : ∀ v : X → ℝ, ∀ hv : Smooth v,
      ∫ x, u x * la c hv x ∂(μ c) = ∫ x, v x * quot c ρ x ∂(μ c)) :
    ∃ u' : X → ℝ, Smooth u' ∧ ∀ᵐ t ∂(μ c), u t = u' t := by
  refine glue c fun x => ?_
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  obtain ⟨R, Rpos, hR⟩ := Metric.isOpen_iff.1 e.1.open_target z hz
  let δ := R / 6
  have hδ : 0 < δ := by positivity
  have sub : Metric.ball z (6*δ) ⊆ e.1.target := by
    have : 6 * δ = R := by simp only [δ]; ring
    rw [this]; exact hR
  have K : Metric.closedBall z (4*δ) ⊆ e.1.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans sub
  have iU : IntegrableOn (fun y => u (e.1.symm y)) (Metric.ball z (4*δ)) := by
    have i1 := iu.integrableOn (s := e.1.source)
    have m := (symm_meas e).mono_ac (withDensity_absolutelyContinuous _
      fun z => ENNReal.ofReal (c.sden e z))
    rw [IntegrableOn, Integral.restrict_eq] at i1
    have i2 := i1.comp_aemeasurable m
    rw [integrable_withDensity_iff_integrable_smul₀' (sden_meas c e)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at i2
    have i3 : IntegrableOn (fun y => (c.sden e y)⁻¹ *
        ((ENNReal.ofReal (c.sden e y)).toReal • (u ∘ e.1.symm) y)) (Metric.closedBall z (4*δ)) :=
      IntegrableOn.continuousOn_mul
        (((c.σ.smooth e).continuousOn.mono K).inv₀ fun y hy => (c.sden_pos (K hy)).ne')
        (IntegrableOn.mono_set i2 K) (isCompact_closedBall _ _)
    refine IntegrableOn.congr_fun (i3.mono_set Metric.ball_subset_closedBall) (fun y hy => ?_)
      measurableSet_ball
    have p := c.sden_pos (K (Metric.ball_subset_closedBall hy))
    simp only [ENNReal.toReal_ofReal p.le, smul_eq_mul, Function.comp]
    rw [← mul_assoc, inv_mul_cancel₀ p.ne', one_mul]
  obtain ⟨v, sv, hv⟩ := Weyl.regular hδ iU ((ρ.smooth e).mono sub) fun φ sφ cφ tφ => by
    -- carry the test function to the surface
    have tT : tsupport φ ⊆ e.1.target := tφ.trans (Metric.ball_subset_closedBall.trans K)
    obtain ⟨sw, tw⟩ := to_surface sφ cφ e tT
    have k := weak _ sw
    have z0 : ∀ x ∉ e.1.source, la c sw x = 0 := fun x hx => by
      obtain ⟨e', y, hy, rfl⟩ := chart_of x
      refine cancel c hy ?_
      rw [← quot_spec c _ e' hy, smul_zero]
      have : (e.1.source.indicator (φ ∘ e.1)) ∘ e'.1.symm =ᶠ[𝓝 y] fun _ => 0 :=
        (e'.1.continuousAt_symm hy).eventually
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (tw h))
      simp only [lapF]
      rw [(laplacian_congr_nhds this).eq_of_nhds]; simp
    have m1 : AEStronglyMeasurable (fun x => u x * la c sw x) (μ c) :=
      iu.aestronglyMeasurable.mul (quot_smooth c _).continuous.aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun x => e.1.source.indicator (φ ∘ e.1) x * quot c ρ x) (μ c) :=
      (sw.continuous.mul (quot_smooth c ρ).continuous).aestronglyMeasurable
    rw [int_chart c e m1 (fun x hx => by rw [z0 x hx, mul_zero]),
      int_chart c e m2 (fun x hx => by rw [indicator_of_notMem hx, zero_mul])] at k
    have off : ∀ y ∉ e.1.target, φ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (tT h)
    have off' : ∀ y ∉ e.1.target, (Δ φ) y = 0 := fun y hy => by
      rw [(laplacian_congr_nhds
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hy (tT h))).eq_of_nhds]
      exact congrFun (laplacian_const (c := (0:ℝ))) y
    have l1 : ∫ y in e.1.target, u (e.1.symm y) * (Δ φ) y = ∫ y, u (e.1.symm y) * (Δ φ) y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [off' y hy, mul_zero]
    have l2 : ∫ y in e.1.target, ρ.den e y * φ y = ∫ y, ρ.den e y * φ y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [off y hy, mul_zero]
    rw [← l1, ← l2]
    refine Eq.trans ?_ (k.trans ?_)
    · refine setIntegral_congr_fun e.1.open_target.measurableSet fun y hy => ?_
      have q := quot_spec c (lapF _ sw) e hy
      have ev : (e.1.source.indicator (φ ∘ e.1)) ∘ e.1.symm =ᶠ[𝓝 y] φ := by
        filter_upwards [e.1.open_target.mem_nhds hy] with t ht
        simp only [Function.comp, indicator_of_mem (e.1.map_target ht), e.1.right_inv ht]
      simp only [lapF, (laplacian_congr_nhds ev).eq_of_nhds, smul_eq_mul] at q
      simp only [smul_eq_mul]
      rw [q]; simp only [la, lapF]; ring
    · refine setIntegral_congr_fun e.1.open_target.measurableSet fun y hy => ?_
      have q := quot_spec c ρ e hy
      simp only [smul_eq_mul] at q ⊢
      rw [q, indicator_of_mem (e.1.map_target hy), Function.comp, e.1.right_inv hy]; ring
  exact ⟨e, z, δ, v, hδ, rfl, (Metric.ball_subset_ball (by linarith)).trans sub, sv, hv⟩

/-- A continuous function whose square has the integral zero is zero. -/
lemma sq_zero {w : X → ℝ} (cw : Continuous w) (n : ∀ x, 0 ≤ w x) (h : ∫ x, w x ∂(μ c) = 0) :
    ∀ x, w x = 0 := by
  have z := (integral_eq_zero_iff_of_nonneg n (integrable c cw)).1 h
  exact congrFun (Continuous.ae_eq_iff_eq (μ c) (g := fun _ => (0:ℝ)) cw continuous_const |>.1 z)

/-- **Step 4**, existence for a real form. -/
theorem solve_real [ConnectedSpace X] (ρ : Form2 X ℝ) (h : ∫ x, quot c ρ x ∂(μ c) = 0) :
    ∃ (u : X → ℝ) (hu : Smooth u), ∀ x, la c hu x = quot c ρ x := by
  have cr := (quot_smooth c ρ).continuous
  obtain ⟨-, u, mu, -, weak⟩ := Generalised.generalised c cr h
  obtain ⟨u', su, eq⟩ := smooth_solution c (mu.integrable (by norm_num)) ρ weak
  refine ⟨u', su, ?_⟩
  have cl : Continuous (la c su) := (quot_smooth c _).continuous
  -- two integrations by parts
  have all : ∀ v : X → ℝ, ∀ hv : Smooth v,
      ∫ x, v x * la c su x ∂(μ c) = ∫ x, v x * quot c ρ x ∂(μ c) := fun v hv => by
    rw [green c hv su, gr_comm c hv su, ← green c su hv, ← weak v hv]
    refine integral_congr_ae ?_
    filter_upwards [eq] with x hx; rw [hx]
  -- take `v` to be the difference of the two sides
  let v : X → ℝ := fun x => la c su x + -1 * quot c ρ x
  have sv : Smooth v := Smooth.add (quot_smooth c _) (Generalised.V.smul_smooth (quot_smooth c ρ) _)
  have z : ∫ x, v x * v x ∂(μ c) = 0 := by
    have e : ∀ x, v x * v x = v x * la c su x - v x * quot c ρ x := fun x => by
      simp only [v]; ring
    simp_rw [e]
    have i1 : Integrable (fun x => v x * la c su x) (μ c) := integrable c (sv.continuous.mul cl)
    have i2 : Integrable (fun x => v x * quot c ρ x) (μ c) := integrable c (sv.continuous.mul cr)
    rw [integral_sub i1 i2, all v sv, sub_self]
  intro x
  have := sq_zero c (sv.continuous.mul sv.continuous) (fun x => mul_self_nonneg _) z x
  have h3 : la c su x + -1 * quot c ρ x = 0 := mul_self_eq_zero.1 this
  linarith

lemma gr_const (a : ℝ) {v : X → ℝ} (hv : Smooth v) (x : X) :
    gr c (smooth_const a) hv x = 0 := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  rw [← quot_spec c _ e hz, smul_zero]
  have : (fun _ : X => a) ∘ e.1.symm = fun _ => a := rfl
  simp [gradF, this]

/-- The integral of `d*du` is zero. -/
lemma lap_mean {u : X → ℝ} (hu : Smooth u) : ∫ x, la c hu x ∂(μ c) = 0 := by
  have := green c (smooth_const (1:ℝ)) hu
  simp only [one_mul] at this
  rw [this]; simp [gr_const]

/-- **Step 4**, uniqueness: if `d*dw = 0`, then `dw = 0`, and `w` is constant. -/
theorem unique_real [ConnectedSpace X] {w : X → ℝ} (hw : Smooth w) (h : ∀ x, la c hw x = 0)
    (x y : X) : w x = w y := by
  have g := green c hw hw
  simp only [h, mul_zero, integral_zero] at g
  have z : ∀ x, gr c hw hw x = 0 :=
    sq_zero c (quot_smooth c _).continuous (gr_nonneg c hw) (by linarith)
  have loc : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨e, s, hs, rfl⟩ := chart_of t
    obtain ⟨R, Rpos, hR⟩ := Metric.isOpen_iff.1 e.1.open_target s hs
    have dz : ∀ y ∈ e.1.target, fderiv ℝ (w ∘ e.1.symm) y = 0 := fun y hy => by
      have q : _ = c.sden e y • gr c hw hw (e.1.symm y) := quot_spec c (gradF w w hw hw) e hy
      rw [z, smul_zero] at q
      simp only [gradF] at q
      obtain ⟨q1, q2⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 q
      ext v
      rw [Energy.split _ v, mul_self_eq_zero.1 q1, mul_self_eq_zero.1 q2]; simp
    have con : ∀ y ∈ Metric.ball s R, w (e.1.symm y) = w (e.1.symm s) := fun y hy =>
      Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := w ∘ e.1.symm)
        (convex_ball s R).isPreconnected
        (((hw e).differentiableOn (by simp)).mono hR) (fun y hy => dz y (hR hy)) hy
        (Metric.mem_ball_self Rpos)
    have o : IsOpen (e.1.symm '' Metric.ball s R) :=
      e.1.symm.isOpen_image_of_subset_source Metric.isOpen_ball hR
    filter_upwards [o.mem_nhds ⟨s, Metric.mem_ball_self Rpos, rfl⟩] with t ht
    obtain ⟨y, hy, rfl⟩ := ht
    exact con y hy
  exact loc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

/-! ### Complex functions and forms -/

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A linear function of a form. -/
def mapF (L : F →L[ℝ] G) (ρ : Form2 X F) : Form2 X G where
  den e z := L (ρ.den e z)
  smooth e := L.contDiff.comp_contDiffOn (ρ.smooth e)
  change e e' z hz := by rw [ρ.change e e' z hz, map_smul]

lemma quot_map (L : F →L[ℝ] G) (ρ : Form2 X F) (x : X) : quot c (mapF L ρ) x = L (quot c ρ x) := by
  simp only [quot, mapF, map_smul]

lemma smooth_map (L : F →L[ℝ] G) {u : X → F} (hu : Smooth u) : Smooth fun x => L (u x) :=
  fun e => L.contDiff.comp_contDiffOn (hu e)

lemma la_map (L : F →L[ℝ] G) {u : X → F} (hu : Smooth u) (x : X) :
    la c (smooth_map L hu) x = L (la c hu x) := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  rw [← quot_spec c _ e hz, ← map_smul, ← quot_spec c _ e hz]
  exact ((hu.at e hz).of_le (by simp)).laplacian_CLM_comp_left

lemma la_add {u v : X → F} (hu : Smooth u) (hv : Smooth v) (x : X) :
    la c (Smooth.add hu hv) x = la c hu x + la c hv x := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  rw [← quot_spec c _ e hz, smul_add, ← quot_spec c _ e hz, ← quot_spec c _ e hz]
  exact ((hu.at e hz).of_le (by simp)).laplacian_add ((hv.at e hz).of_le (by simp))
end

/-- `geo.riemann-roch.poisson.proof`. On a compact Riemann surface the equation `d*du = ρ` has a
smooth complex solution if and only if `∫ρ = 0`, and two solutions differ by a constant. The
equation is written in the charts: `u_xx + u_yy = f` where `ρ = f dx ∧ dy`; the integral is the one
of `geo.riemann-roch.forms`, for any functions `χ_i` that cut the surface into pieces. -/
theorem poisson {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (c : Cutoff X) (ρ : Form2 X ℂ) :
    ((∃ u : X → ℂ, Smooth u ∧ ∀ e : Chart X, ∀ z ∈ e.1.target,
        (Δ (u ∘ e.1.symm)) z = ρ.den e z) ↔ c.integral ρ = 0) ∧
    ∀ u u' : X → ℂ, Smooth u → Smooth u' →
      (∀ e : Chart X, ∀ z ∈ e.1.target, (Δ (u ∘ e.1.symm)) z = ρ.den e z) →
      (∀ e : Chart X, ∀ z ∈ e.1.target, (Δ (u' ∘ e.1.symm)) z = ρ.den e z) →
      ∃ a : ℂ, ∀ x, u x = u' x + a := by
  borelize X
  have iff : ∀ {u : X → ℂ} (hu : Smooth u), (∀ e : Chart X, ∀ z ∈ e.1.target,
      (Δ (u ∘ e.1.symm)) z = ρ.den e z) ↔ ∀ x, la c hu x = quot c ρ x := by
    intro u hu
    constructor
    · intro h x
      obtain ⟨e, z, hz, rfl⟩ := chart_of x
      refine cancel c hz ?_
      rw [← quot_spec c _ e hz, ← quot_spec c _ e hz]; exact h e z hz
    · intro h e z hz
      have q : _ = c.sden e z • la c hu (e.1.symm z) := quot_spec c (lapF u hu) e hz
      rw [h, ← quot_spec c ρ e hz] at q
      exact q
  have iq : Integrable (quot c ρ) (μ c) := integrable c (quot_smooth c ρ).continuous
  have part : ∀ L : ℂ →L[ℝ] ℝ, ∫ x, quot c (mapF L ρ) x ∂(μ c) = L (∫ x, quot c ρ x ∂(μ c)) := by
    intro L; simp_rw [quot_map]; exact L.integral_comp_comm iq
  rw [Integral.integral_eq]
  refine ⟨⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨u, hu, h⟩
    rw [iff hu] at h
    have p : ∀ L : ℂ →L[ℝ] ℝ, L (∫ x, quot c ρ x ∂(μ c)) = 0 := fun L => by
      rw [← part, ← lap_mean c (smooth_map L hu)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [quot_map, la_map c L hu, h]
    exact Complex.ext (p reCLM) (p imCLM)
  · obtain ⟨a, ha, h1⟩ := solve_real c (mapF reCLM ρ) (by rw [part, h, map_zero])
    obtain ⟨b, hb, h2⟩ := solve_real c (mapF imCLM ρ) (by rw [part, h, map_zero])
    let A : ℝ →L[ℝ] ℂ := ofRealCLM
    let B : ℝ →L[ℝ] ℂ := I • ofRealCLM
    have su := Smooth.add (smooth_map A ha) (smooth_map B hb)
    refine ⟨_, su, (iff su).2 fun x => ?_⟩
    rw [la_add c (smooth_map A ha) (smooth_map B hb), la_map c A ha, la_map c B hb, h1, h2,
      quot_map, quot_map]
    simp only [A, B, ofRealCLM_apply, _root_.smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul]
    rw [mul_comm]; exact re_add_im _
  · intro u u' hu hu' h h'
    rw [iff hu] at h
    rw [iff hu'] at h'
    have sw : Smooth fun x => u x + (-ContinuousLinearMap.id ℝ ℂ) (u' x) :=
      Smooth.add hu (smooth_map _ hu')
    have z : ∀ x, la c sw x = 0 := fun x => by
      rw [la_add c hu (smooth_map _ hu'), la_map c _ hu', h, h']; simp
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    refine ⟨u x0 - u' x0, fun x => ?_⟩
    have k : ∀ L : ℂ →L[ℝ] ℝ, L (u x - u' x) = L (u x0 - u' x0) := fun L => by
      have := unique_real c (smooth_map L sw) (fun x => by rw [la_map c L sw, z, map_zero]) x x0
      simpa [sub_eq_add_neg] using this
    have : u x - u' x = u x0 - u' x0 := Complex.ext (k reCLM) (k imCLM)
    rw [← this]; ring

end Arche.Lessons.GeoRiemannRoch.Poisson
