import Arche.Lessons.Astra.AnaPiecesComputation1.Shared

namespace Arche.Lessons.Astra.AnaPiecesComputation1.WeakLimit
open Shared MeasureTheory Filter Topology Set Metric
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Weak
open scoped ContDiff RealInnerProductSpace ENNReal Gradient Convolution
noncomputable section

/- Shrink each triangle instead of rescaling the weak derivatives. Convolve
inside the original triangle. Jensen bounds the second derivatives, and
Fatou passes the directional estimate to the limit. -/

variable {U K T : Set P} {u : P → ℝ} {g : P → P} {H : Fin 2 → P → P}

lemma contract (φ : ContDiffBump (0 : P)) (hg : MemLp g 2 volume) :
    eLpNorm (mean φ g) 2 volume ≤ eLpNorm g 2 volume := by
  -- The normalized measure and the product measurability argument are from
  -- SobolevSpaces.Weak.mean_sub_le, now applied directly to the function.
  have li := hg.locallyIntegrable (by norm_num)
  let ν : Measure P := volume.withDensity fun y => ENNReal.ofReal (φ.normed volume y)
  have mρ : Measurable fun y => ENNReal.ofReal (φ.normed volume y) :=
    φ.continuous_normed.measurable.ennreal_ofReal
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
        (.of_forall fun y => φ.nonneg_normed y), φ.integral_normed, ENNReal.ofReal_one]⟩
  have ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have meas : AEStronglyMeasurable (Function.uncurry fun x y => g (x - y))
      ((volume : Measure P).prod ν) := by
    have a : AEStronglyMeasurable (fun z : P × P => g (z.1 - z.2)) (volume.prod volume) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact a.mono_ac (Measure.AbsolutelyContinuous.rfl.prod ac)
  refine mean_le (by norm_num) (by norm_num) (mean_smooth φ li).continuous.aestronglyMeasurable
    meas (.of_forall fun x => ?_) (.of_forall fun y => ?_)
  · rw [mean,lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ mρ.aemeasurable
      (.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [eNorm_smul, Real.eNorm_of_nonneg (φ.nonneg_normed y)]
    rfl
  · exact (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (measurePreserving_sub_right volume y)).le

lemma sq_int {μ : Measure P} (h : MemLp g 2 μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  have d : (eLpNorm g 2 μ).toReal = ‖h.toLp g‖ := (Lp.norm_toLp g h).symm
  rw [d, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

lemma zeroExt (hU : IsOpen U) (hu : HasGrad U 2 u g) :
    HasGrad U 2 (U.indicator u) (U.indicator g) := by
  have eu : U.indicator u =ᵐ[volume.restrict U] u :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hx => indicator_of_mem hx _
  have eg : U.indicator g =ᵐ[volume.restrict U] g :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hx => indicator_of_mem hx _
  refine ⟨hu.fun_mem.ae_eq eu.symm, hu.grad_mem.ae_eq eg.symm, ?_⟩
  intro i ψ hψ
  refine (integral_congr_ae (eu.mul EventuallyEq.rfl)).trans ((hu.weak i ψ hψ).trans ?_)
  congr 1
  apply integral_congr_ae
  filter_upwards [eg] with x hx
  simp [hx]

lemma extLp {Y : Type*} [NormedAddCommGroup Y] (hU : IsOpen U) {f : P → Y}
    (hf : MemLp f 2 (volume.restrict U)) : MemLp (U.indicator f) 2 volume :=
  (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hf

lemma first (φ : ContDiffBump (0 : P)) (hU : IsOpen U) (hu : HasGrad U 2 u g)
    {x : P} (hx : closedBall x φ.rOut ⊆ U) :
    ∇ (mean φ (U.indicator u)) x = mean φ (U.indicator g) x :=
  grad_mean φ (extLp hU hu.fun_mem) (extLp hU hu.grad_mem) (zeroExt hU hu).weak hx

lemma second (φ : ContDiffBump (0 : P)) (hU : IsOpen U) (hu : HasGrad U 2 u g)
    (i : Fin 2) (hh : HasGrad U 2 (fun x => g x i) (H i))
    {x : P} (hx : closedBall x (2 * φ.rOut) ⊆ U) :
    row (mean φ (U.indicator u)) i x = mean φ (U.indicator (H i)) x := by
  have hp := φ.rOut_pos
  have e : (fun y => ∇ (mean φ (U.indicator u)) y i) =ᶠ[𝓝 x]
      mean φ (U.indicator fun y => g y i) := by
    filter_upwards [ball_mem_nhds x hp] with y hy
    have hsub : closedBall y φ.rOut ⊆ U := by
      intro z hz
      apply hx
      rw [mem_closedBall]
      exact (dist_triangle z y x).trans (by linarith [mem_closedBall.mp hz,mem_ball.mp hy])
    rw [first φ hU hu hsub]
    have a := (EuclideanSpace.proj i : P →L[ℝ] ℝ).integral_comp_comm
      (mean_int φ ((extLp hU hu.grad_mem).locallyIntegrable (by norm_num)) y)
    unfold mean
    rw [show (∫ z, φ.normed volume z • U.indicator g (y-z)) i =
        (EuclideanSpace.proj i : P →L[ℝ] ℝ) (∫ z, φ.normed volume z • U.indicator g (y-z))
        from rfl, ← a]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : y-z ∈ U <;> simp [hz]
  exact e.gradient_eq.trans (first φ hU hh ((closedBall_subset_closedBall (by linarith)).trans hx))

lemma mass_le (φ : ContDiffBump (0 : P)) (hU : IsOpen U) (hu : HasGrad U 2 u g)
    (hh : ∀ i, HasGrad U 2 (fun x => g x i) (H i)) (hK : IsCompact K)
    (sub : ∀ x ∈ K, closedBall x (2 * φ.rOut) ⊆ U) :
    mass K (row (mean φ (U.indicator u))) ≤ mass U H := by
  apply Finset.sum_le_sum
  intro i _
  have hl := extLp hU (hh i).grad_mem
  let M := mean φ (U.indicator (H i))
  have hc := contract φ hl
  have hm : MemLp M 2 volume := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
    (hc.trans_lt hl.eLpNorm_lt_top)
  have e : ∫ x in K, ‖row (mean φ (U.indicator u)) i x‖ ^ 2 =
      ∫ x in K, ‖M x‖ ^ 2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    dsimp only
    rw [second φ hU hu i (hh i) (sub x hx)]
  rw [e,sq_int (hm.restrict K),sq_int (hh i).grad_mem]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet] at hc
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (hh i).grad_mem.eLpNorm_lt_top.ne ((eLpNorm_restrict_le M 2 volume K).trans hc)) _

open AffineMap

lemma compact_tri (p q r : P) : IsCompact (tri p q r) :=
  Set.Finite.isCompact_convexHull ℝ (by simp)

lemma vertices (p q r : P) : p ∈ tri p q r ∧ q ∈ tri p q r ∧ r ∈ tri p q r := by
  have h : ({p,q,r} : Set P) ⊆ tri p q r := subset_convexHull ℝ _
  exact ⟨h (by simp), h (by simp), h (by simp)⟩

lemma tri_ae (p q r : P) :
    (volume : Measure P).restrict (tri p q r) = volume.restrict (interior (tri p q r)) := by
  have t : Convex ℝ (tri p q r) := convex_convexHull _ _
  have m : ∀ᵐ x ∂volume, x ∉ frontier (tri p q r) :=
    ae_iff.mpr (by simpa using t.addHaar_frontier volume)
  apply Measure.restrict_congr_set
  filter_upwards [m] with x hx
  exact ⟨fun h => by_contra fun k => hx ⟨subset_closure h,k⟩, fun h => interior_subset h⟩

def eps (j : ℕ) := 1 / ((j : ℝ) + 1)
lemma eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity
lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def ratio (j : ℕ) := (1 + eps j)⁻¹
def shr (c : P) (j : ℕ) := homothety c (ratio j)

lemma ratio_pos (j : ℕ) : 0 < ratio j := inv_pos.mpr (by linarith [eps_pos j])
lemma ratio_lt (j : ℕ) : ratio j < 1 := inv_lt_one_of_one_lt₀ (by linarith [eps_pos j])

lemma shr_lim (c x : P) : Tendsto (fun j => shr c j x) atTop (𝓝 x) := by
  have h : Tendsto ratio atTop (𝓝 1) := by
    simpa [ratio] using! (eps_lim.const_add (1:ℝ)).inv₀ (by norm_num)
  simpa [shr,homothety_apply] using (h.smul_const (x-c)).add_const c

lemma shr_dist (c p q : P) (j : ℕ) : ‖shr c j q - shr c j p‖ ≤ ‖q-p‖ := by
  simp only [shr,homothety_apply,vsub_eq_sub,vadd_eq_add,add_sub_add_right_eq_sub,
    ← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (ratio_pos j).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (ratio_lt j).le

lemma shr_tri (c p q r : P) (j : ℕ) :
    tri (shr c j p) (shr c j q) (shr c j r) = shr c j '' tri p q r := by
  simp [tri,AffineMap.image_convexHull]

lemma shr_sub {c : P} (hx : c ∈ interior T) (ht : Convex ℝ T) (j : ℕ) :
    shr c j '' T ⊆ interior T := by
  rintro _ ⟨y,hy,rfl⟩
  apply ht.openSegment_interior_closure_subset_interior hx (subset_closure hy)
  refine ⟨1 - ratio j, ratio j, sub_pos.mpr (ratio_lt j), ratio_pos j, by ring, ?_⟩
  simp [shr,homothety_apply]
  module

lemma shr_inner {c : P} (hx : c ∈ interior T) (j : ℕ) :
    (interior (shr c j '' T)).Nonempty :=
  ⟨_, (homothety_isOpenMap c (ratio j) (ratio_pos j).ne').image_interior_subset
    _ ⟨c,hx,rfl⟩⟩

lemma exhaust (c : P) {x : P} (hx : x ∈ interior T) :
    ∀ᶠ j in atTop, x ∈ shr c j '' T := by
  have h : Tendsto (fun j => (1 + eps j) • (x-c) + c) atTop (𝓝 x) := by
    simpa using ((eps_lim.const_add (1:ℝ)).smul_const (x-c)).add_const c
  filter_upwards [h.eventually (mem_interior_iff_mem_nhds.mp hx)] with j hj
  refine ⟨_,hj,?_⟩
  have hz : 1 + eps j ≠ 0 := by linarith [eps_pos j]
  simp [shr,homothety_apply,ratio,inv_smul_smul₀ hz]

lemma kernels {K : ℕ → Set P} (hk : ∀ j, IsCompact (K j)) (hu : IsOpen U) (s : ∀ j, K j ⊆ U) :
    ∃ φ : ℕ → ContDiffBump (0:P), Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) ∧
      (∀ j, (φ j).rOut ≤ 2 * (φ j).rIn) ∧
      ∀ j, ∀ x ∈ K j, closedBall x (2 * (φ j).rOut) ⊆ U := by
  choose δ hp hs using fun j => (hk j).exists_cthickening_subset_open hu (s j)
  let d := fun j => min (eps j) (δ j / 2)
  have hd (j) : 0 < d j := lt_min (eps_pos j) (half_pos (hp j))
  refine ⟨fun j => bump 2 (d j) (hd j), ?_, ?_, ?_⟩
  · exact squeeze_zero (fun j => (hd j).le) (fun j => min_le_left _ _) eps_lim
  · intro j
    change d j ≤ 2 * (d j / 2)
    linarith
  · intro j x hx y hy
    apply hs j
    apply Metric.mem_cthickening_of_dist_le _ x _ _ hx
    have e : dist y x ≤ 2 * d j := mem_closedBall.mp hy
    linarith [show d j ≤ δ j / 2 from min_le_right _ _]

lemma values (cu : ContinuousOn u T) (ht : IsCompact T)
    (hu : IsOpen U) (s : U ⊆ T) (hf : MemLp u 2 (volume.restrict U))
    {a : ℕ → P} {x : P} (hx : x ∈ T) (ha : Tendsto a atTop (𝓝 x))
    {φ : ℕ → ContDiffBump (0:P)} (hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0))
    (hs : ∀ j, closedBall (a j) (2 * (φ j).rOut) ⊆ U) :
    Tendsto (fun j => mean (φ j) (U.indicator u) (a j)) atTop (𝓝 (u x)) := by
  have hau (j) : a j ∈ U := hs j (mem_closedBall_self (by have := (φ j).rOut_pos; positivity))
  have hr : Tendsto (fun j => u (a j)) atTop (𝓝 (u x)) :=
    (cu x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall fun j => s (hau j)⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (ht.uniformContinuousOn_of_continuous cu) (ε/2) (half_pos hε)
  filter_upwards [hφ.eventually (gt_mem_nhds hδ),Metric.tendsto_nhds.mp hr (ε/2) (half_pos hε)]
    with j hj h'
  have b : dist (mean (φ j) (U.indicator u) (a j)) (U.indicator u (a j)) ≤ ε/2 := by
    apply ContDiffBump.dist_normed_convolution_le (extLp hu hf).aestronglyMeasurable
    intro y hy
    have hy' : y ∈ U := hs j (mem_closedBall.mpr (by linarith [mem_ball.mp hy, (φ j).rOut_pos]))
    rw [indicator_of_mem hy', indicator_of_mem (hau j)]
    exact (h y (s hy') _ (s (hau j)) ((mem_ball.mp hy).trans hj)).le
  rw [indicator_of_mem (hau j)] at b
  exact (dist_triangle _ (u (a j)) _).trans_lt (by linarith)

/-- Fatou on domains that eventually contain each point of U. -/
lemma pass {K : ℕ → Set P} (hk : ∀ j, IsCompact (K j)) (hu : IsOpen U)
    {b : ℝ} (hb : 0 ≤ b) {f : ℕ → P → ℝ} {v : P → ℝ}
    (cf : ∀ j, Continuous (f j))
    (mv : AEStronglyMeasurable v (volume.restrict U))
    (lim : ∀ᵐ x ∂volume, x ∈ U → Tendsto (fun j => f j x) atTop (𝓝 (v x)))
    (inc : ∀ x ∈ U, ∀ᶠ j in atTop, x ∈ K j)
    (est : ∀ j, (∫ x in K j, f j x ^ 2) ≤ b) :
    (∫ x in U, v x ^ 2) ≤ b := by
  let F := fun j => (K j).indicator (fun x => ENNReal.ofReal (f j x ^ 2))
  have m (j) : Measurable (F j) :=
    ((cf j).pow 2).measurable.ennreal_ofReal.indicator (hk j).measurableSet
  have B (j) : ∫⁻ x, F j x ≤ ENNReal.ofReal b := by
    unfold F
    rw [lintegral_indicator (hk j).measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x => f j x ^ 2) (((cf j).pow 2).continuousOn.integrableOn_compact (hk j))
        (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (est j)
  have mv' : AEStronglyMeasurable (fun x => v x ^ 2) (volume.restrict U) :=
    (mv.aemeasurable.pow_const _).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) mv']
  apply ENNReal.toReal_le_of_le_ofReal hb
  rw [← lintegral_indicator hu.measurableSet]
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) m).trans ?_)
  · filter_upwards [lim] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
      have t : Tendsto (fun j => F j x) atTop (𝓝 (ENNReal.ofReal (v x ^ 2))) := by
        apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx h).pow 2)).congr'
        filter_upwards [inc x h] with j hj
        simp [F,hj]
      exact t.liminf_eq.ge
    · rw [indicator_of_notMem h]
      exact bot_le
  · refine liminf_le_of_le (by isBoundedDefault) ?_
    intro t ht
    obtain ⟨j,hj⟩ := ht.exists
    exact hj.trans (B j)

lemma mass_nn (T : Set P) (H : Fin 2 → P → P) : 0 ≤ mass T H :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem bound (smooth : SmoothBound) (p q r : P) (h : ℝ)
    (hi : (interior (tri p q r)).Nonempty) (hq : ‖q-p‖ ≤ h) (hr : ‖r-p‖ ≤ h)
    (u : P → ℝ) (g : P → P) (H : Fin 2 → P → P) (cu : ContinuousOn u (tri p q r))
    (gu : HasGrad (interior (tri p q r)) 2 u g)
    (gg : ∀ i, HasGrad (interior (tri p q r)) 2 (fun x => g x i) (H i)) :
    side (tri p q r) g u p q ≤ 40 * h^2 * ‖q-p‖^2 * mass (tri p q r) H := by
  let T := tri p q r
  let U := interior T
  have hu : IsOpen U := isOpen_interior
  obtain ⟨c,hc⟩ := hi
  let K := fun j => tri (shr c j p) (shr c j q) (shr c j r)
  have hK (j) : IsCompact (K j) := compact_tri _ _ _
  have sub (j) : K j ⊆ U := by
    unfold K
    rw [shr_tri]
    exact shr_sub hc (convex_convexHull ℝ _) j
  obtain ⟨φ,hφ,hratio,balls⟩ := kernels hK hu sub
  let w := fun j => mean (φ j) (U.indicator u)
  have cw (j) : ContDiff ℝ ∞ (w j) :=
    mean_smooth _ ((extLp hu gu.fun_mem).locallyIntegrable (by norm_num))
  have corners (a : P) (ha : a ∈ T) (hm : ∀ j, shr c j a ∈ K j) :
      Tendsto (fun j => w j (shr c j a)) atTop (𝓝 (u a)) :=
    values cu (compact_tri p q r) hu interior_subset gu.fun_mem ha (shr_lim c a) hφ
      (fun j => balls j _ (hm j))
  have cp := corners p (vertices p q r).1 (fun j => (vertices _ _ _).1)
  have cq := corners q (vertices p q r).2.1 (fun j => (vertices _ _ _).2.1)
  have inside (x) (hx : x ∈ U) : ∀ᶠ j in atTop, x ∈ K j := by
    simp only [K, shr_tri]
    exact exhaust c hx
  have eqm : mass T H = mass U H := by
    unfold mass T U
    rw [tri_ae]
  let f := fun j x => inner ℝ (∇ (w j) x) (shr c j q - shr c j p) -
    (w j (shr c j q) - w j (shr c j p))
  let v := fun x => inner ℝ (g x) (q-p) - (u q - u p)
  change (∫ x in T, v x ^ 2) ≤ 40 * h^2 * ‖q-p‖^2 * mass T H
  rw [eqm]
  change (∫ x in tri p q r, v x ^ 2) ≤ _
  rw [tri_ae]
  refine pass (f := f) (v := v) hK hu (mul_nonneg (by positivity) (mass_nn _ _))
    ?_ ?_ ?_ inside ?_
  · intro j
    exact ((continuous_grad ((cw j).of_le (by simp))).inner continuous_const).sub continuous_const
  · exact (gu.grad_mem.aestronglyMeasurable.inner aestronglyMeasurable_const).sub
      aestronglyMeasurable_const
  · have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ
      (Eventually.of_forall hratio) ((extLp hu gu.grad_mem).locallyIntegrable (by norm_num))
    filter_upwards [ae] with x hx hxu
    rw [indicator_of_mem hxu] at hx
    have lx : Tendsto (fun j => ∇ (w j) x) atTop (𝓝 (g x)) := by
      apply hx.congr'
      filter_upwards [inside x hxu] with j hj
      exact (first (φ j) hu gu ((closedBall_subset_closedBall
        (by linarith [(φ j).rOut_pos])).trans (balls j _ hj))).symm
    exact (lx.inner ((shr_lim c q).sub (shr_lim c p))).sub (cq.sub cp)
  · intro j
    have hk : (interior (K j)).Nonempty := by
      rw [show K j = _ from shr_tri c p q r j]
      exact shr_inner hc j
    refine (smooth _ _ _ h hk ((shr_dist c p q j).trans hq) ((shr_dist c p r j).trans hr)
      (w j) (cw j)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (shr_dist c p q j) _) (by positivity)) (mass_le (φ j) hu gu gg (hK j) (balls j))
      (mass_nn _ _) (by positivity)

end
end Arche.Lessons.Astra.AnaPiecesComputation1.WeakLimit
