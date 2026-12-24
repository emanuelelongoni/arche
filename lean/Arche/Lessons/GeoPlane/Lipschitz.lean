import Arche.Lessons.GeoPlane.Shared
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A Lipschitz function that is `0` outside a bounded open set `Ω` belongs to `H¹₀(Ω)`. This is
the second half of step 2 of geo.drums.transplant.proof. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Lipschitz
open MeasureTheory Filter Set Metric Shared
open scoped Topology ContDiff Convolution NNReal ENNReal RealInnerProductSpace

lemma norm_gradient (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

lemma measurable_gradient (f : E → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

/-- Along a line on which `f` has a derivative that is not `0`, a zero is isolated. So almost
everywhere on the set `f = 0` the derivative is `0`. -/
lemma zero_dir {f : E → ℝ} (hf : Continuous f) (v : E) :
    ∀ᵐ x : E, f x = 0 → DifferentiableAt ℝ f x → fderiv ℝ f x v = 0 := by
  let A : ℕ → Set E := fun m =>
    {x | f x = 0 ∧ ∀ q : ℚ, q ≠ 0 → |(q : ℝ)| < 1/(m+1) → f (x + (q : ℝ) • v) ≠ 0}
  have null : ∀ m, volume (A m) = 0 := by
    intro m
    let q : ℕ → ℚ := fun n => 1/((m+1)*(n+2))
    have pm : (0 : ℝ) < m+1 := by positivity
    have qle : ∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < 1/(m+1) := by
      intro n
      have : (0 : ℝ) < n+2 := by positivity
      refine ⟨by simp only [q]; push_cast; positivity, ?_⟩
      simp only [q]; push_cast
      apply one_div_lt_one_div_of_lt pm
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have qi : Function.Injective q := by
      intro a b h
      have pm : (0 : ℚ) < m+1 := by positivity
      have h1 : (0 : ℚ) < a+2 := by positivity
      have h2 : (0 : ℚ) < b+2 := by positivity
      simp only [q] at h
      rw [div_eq_div_iff (by positivity) (by positivity)] at h
      have := mul_left_cancel₀ pm.ne' (by linarith : ((m : ℚ)+1)*(b+2) = (m+1)*(a+2))
      exact_mod_cast (by linarith : (a : ℚ) = b)
    refine Measure.addHaar_eq_zero_of_disjoint_translates volume (fun n => (q n : ℝ) • v) ?_ ?_ ?_
    · refine (isBounded_closedBall (x := (0 : E)) (r := 1/(m+1)*‖v‖)).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (qle n).1.le]
      exact mul_le_mul_of_nonneg_right (qle n).2.le (norm_nonneg _)
    · intro i j ij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨_, rfl, x, hx, rfl⟩ ⟨_, rfl, y, hy, e⟩
      refine hx.2 (q i - q j) (sub_ne_zero.mpr (qi.ne ij)) ?_ ?_
      · rw [abs_lt]; push_cast
        constructor <;> linarith [(qle i).1, (qle i).2, (qle j).1, (qle j).2]
      · have : x + ((q i - q j : ℚ) : ℝ) • v = y := by
          push_cast; rw [sub_smul]
          have e : (q j : ℝ) • v + y = (q i : ℝ) • v + x := e
          rw [← add_sub_assoc, add_comm x, ← e]; abel
        rw [this]; exact hy.1
    · change MeasurableSet ({x | f x = 0} ∩
        {x | ∀ q : ℚ, q ≠ 0 → |(q : ℝ)| < 1/(m+1) → f (x + (q : ℝ) • v) ≠ 0})
      refine (measurableSet_eq_fun hf.measurable measurable_const).inter ?_
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter
        fun _ => ?_
      exact (measurableSet_eq_fun (hf.comp (continuous_id.add continuous_const)).measurable
        measurable_const).compl
  have : ∀ᵐ x : E, ∀ m, x ∉ A m := ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp (null m)
  filter_upwards [this] with x hx f0 d
  by_contra ne
  have l : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using d.hasFDerivAt
    have k : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact this.comp_hasDerivAt 0 k
  have ev := l.eventually_ne (c := 0) ne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
  obtain ⟨ε, pε, h⟩ := ev
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt pε
  refine hx m ⟨f0, fun q q0 hq => h ?_ (by simpa using q0)⟩
  rw [Real.dist_eq, sub_zero]; exact hq.trans hm

lemma zero_gradient {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ x : E, f x = 0 → gradient f x = 0 := by
  filter_upwards [hf.ae_differentiableAt, zero_dir hf.continuous (EuclideanSpace.basisFun _ ℝ 0),
    zero_dir hf.continuous (EuclideanSpace.basisFun _ ℝ 1)] with x d a b h
  have : fderiv ℝ f x = 0 := by
    apply ContinuousLinearMap.coe_injective
    refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
    fin_cases i
    · simpa using a h d
    · simpa using b h d
  simp [gradient, this]

/-- The gradient of a mean of `f` is the mean of the gradient. -/
lemma gradient_mean {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) {ρ : E → ℝ}
    (cρ : Continuous ρ) (sρ : HasCompactSupport ρ) (x : E) :
    HasGradientAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient f) x) x := by
  have iρ : Integrable ρ := cρ.integrable_of_hasCompactSupport sρ
  have D := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := (volume : Measure E))
    (F := fun x y => ρ y * f (x - y)) (F' := fun y => ρ y • fderiv ℝ f (x - y)) (x₀ := x)
    (bound := fun y => |ρ y| * K) (s := univ) univ_mem
    (Eventually.of_forall fun z =>
      (cρ.mul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((cρ.mul (hf.continuous.comp (continuous_const.sub
      continuous_id))).integrable_of_hasCompactSupport sρ.mul_right)
    (cρ.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_) (iρ.abs.mul_const _) ?_
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine HasFDerivAt.congr_fderiv (f := fun x => ∫ a, ρ a * f (x - a)) D.2 (Eq.symm ?_)
    have i : Integrable (fun t => ρ t • gradient f (x - t)) :=
      D.1.mono (cρ.aestronglyMeasurable.smul
        ((measurable_gradient f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul, norm_smul, norm_gradient])
    change innerSL ℝ (∫ t, ρ t • gradient f (x - t)) = _
    rw [← (innerSL ℝ).integral_comp_comm i]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    ext v
    simp only [map_smul]
    exact congrArg (ρ t * ·) InnerProductSpace.toDual_symm_apply
  · refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have := hf.dist_le_mul (a-y) (b-y)
    rw [Real.dist_eq, dist_sub_right] at this
    calc _ ≤ |ρ y| * (K * dist a b) := by gcongr
      _ = _ := by simp; ring
  · have := (quasiMeasurePreserving_sub_left (volume : Measure E) x).ae hf.ae_differentiableAt
    filter_upwards [this] with y h
    have k : HasFDerivAt (fun z => f (z - y)) (fderiv ℝ f (x-y)) x := by
      exact (h.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const y)
    simpa using k.const_mul (ρ y)

/-- A Lipschitz function with compact support in `Ω` belongs to `H¹₀(Ω)`: its means are test
functions. -/
lemma compact_rep {Ω : Set E} (hΩ : volume Ω ≠ ⊤) (o : IsOpen Ω) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (cf : HasCompactSupport f) (sf : tsupport f ⊆ Ω) :
    Rep Ω f (gradient f) := by
  obtain ⟨δ, pδ, hδ⟩ := cf.isCompact.exists_cthickening_subset_open o sf
  let ρ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨δ/2/(n+1), δ/(n+1), by positivity, by
      have : (0:ℝ) < n+1 := by positivity
      gcongr; linarith⟩
  have ro : ∀ n, (ρ n).rOut = δ/(n+1) := fun _ => rfl
  have lim0 : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    simp_rw [ro]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let M := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have cg : ∀ x, ‖gradient f x‖ ≤ K := fun x => by
    rw [norm_gradient]; exact norm_fderiv_le_of_lipschitz ℝ hf
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖f x‖ ≤ B := by
    obtain ⟨B, h⟩ := cf.exists_bound_of_continuous hf.continuous
    exact ⟨B, h⟩
  have mean : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {C : ℝ}, 0 ≤ C →
      (∀ x, ‖g x‖ ≤ C) → ∀ n x,
      ‖((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ C := by
    intro F _ _ g C hC h n x
    rw [convolution]
    calc _ ≤ ∫ t, (ρ n).normed volume t * C := by
          refine norm_integral_le_of_norm_le ((ρ n).integrable_normed.mul_const _)
            (Eventually.of_forall fun t => ?_)
          simp only [ContinuousLinearMap.lsmul_apply, norm_smul]
          rw [Real.norm_of_nonneg ((ρ n).nonneg_normed _)]
          exact mul_le_mul_of_nonneg_left (h _) ((ρ n).nonneg_normed _)
      _ = C := by rw [integral_mul_const, (ρ n).integral_normed, one_mul]
  have li : LocallyIntegrable (gradient f) (volume : Measure E) := by
    refine (locallyIntegrable_const (K : ℝ)).mono (measurable_gradient f).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simpa using cg x
  have grad : ∀ n, gradient ((ρ n).normed volume ⋆[M, volume] f) =
      (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient f := fun n =>
    funext fun x => (gradient_mean hf (ρ n).continuous_normed (ρ n).hasCompactSupport_normed
      x).gradient
  have test : ∀ n, Test Ω ((ρ n).normed volume ⋆[M, volume] f) := by
    intro n
    refine ⟨(ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hf.continuous.locallyIntegrable, (ρ n).hasCompactSupport_normed.convolution _ cf, ?_⟩
    refine (closure_minimal (fun x hx => ?_) isClosed_cthickening).trans hδ
    by_contra far
    refine hx ?_
    rw [convolution]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    simp only [M, ContinuousLinearMap.lsmul_apply, Pi.zero_apply, smul_eq_zero]
    by_cases ht : t ∈ ball (0 : E) δ
    · right
      by_contra ne
      refine far (mem_cthickening_of_dist_le x (x-t) δ _ (subset_tsupport f ne) ?_)
      simpa using (mem_ball_zero_iff.mp ht).le
    · left
      have : t ∉ Function.support ((ρ n).normed (volume : Measure E)) := by
        rw [(ρ n).support_normed_eq]
        refine fun h => ht (ball_subset_ball ?_ h)
        rw [ro]
        exact div_le_self pδ.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      simpa using this
  have K2 : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn := Eventually.of_forall fun n => by
    change δ/(n+1) ≤ 2*(δ/2/(n+1))
    apply le_of_eq; ring
  refine Rep.lim hΩ (fun n => (test n).rep) (C := max B K) (fun n x => ?_) (fun n x => ?_)
    hf.continuous.aestronglyMeasurable (measurable_gradient f).aestronglyMeasurable
    (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
  · exact (mean ((norm_nonneg _).trans (hB 0)) hB n x).trans (le_max_left _ _)
  · rw [grad]; exact (mean K.2 cg n x).trans (le_max_right _ _)
  · exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable lim0 K2
      hf.continuous.locallyIntegrable
  · simp_rw [grad]
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable lim0 K2 li

/-- `t - ε` for `t > ε`, `t + ε` for `t < -ε`, and `0` between. -/
def shrink (ε t : ℝ) : ℝ := t - max (-ε) (min ε t)

lemma shrink_lip (ε : ℝ) : LipschitzWith 2 (shrink ε) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have h : |max (-ε) (min ε a) - max (-ε) (min ε b)| ≤ |a-b| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simp
  rw [Real.dist_eq, Real.dist_eq]
  calc _ = |(a-b) - (max (-ε) (min ε a) - max (-ε) (min ε b))| := by simp only [shrink]; ring_nf
    _ ≤ |a-b| + |max (-ε) (min ε a) - max (-ε) (min ε b)| := abs_sub _ _
    _ ≤ _ := by push_cast; linarith

lemma shrink_zero {ε t : ℝ} (h : |t| ≤ ε) : shrink ε t = 0 := by
  rw [abs_le] at h
  simp [shrink, min_eq_right h.2, max_eq_right h.1]

lemma shrink_dist {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : |shrink ε t - t| ≤ ε := by
  simp only [shrink, sub_sub_cancel_left, abs_neg]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma shrink_big {ε t : ℝ} (h : ε < |t|) (hε : 0 ≤ ε) :
    ∃ c, ∀ᶠ s in 𝓝 t, shrink ε s = s - c := by
  rcases lt_abs.mp h with h | h
  · refine ⟨ε, (lt_mem_nhds h).mono fun s hs => ?_⟩
    simp [shrink, min_eq_left hs.le, max_eq_right (by linarith : -ε ≤ ε)]
  · refine ⟨-ε, (gt_mem_nhds (by linarith : t < -ε)).mono fun s hs => ?_⟩
    simp only [shrink]
    rw [min_eq_right (by linarith [show s < -ε from hs]),
      max_eq_left (show s < -ε from hs).le]

/-- A Lipschitz function that is `0` outside the bounded open set `Ω` belongs to `H¹₀(Ω)`. -/
theorem lipschitz_rep {Ω : Set E} (b : Bornology.IsBounded Ω) (o : IsOpen Ω) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzWith K f) (h0 : ∀ x ∉ Ω, f x = 0) : Rep Ω f (gradient f) := by
  have hΩ : volume Ω ≠ ⊤ := b.measure_lt_top.ne
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have pe : ∀ n, 0 < e n := fun n => by simp only [e]; positivity
  have le1 : ∀ n, e n ≤ 1 := fun n => by
    simp only [e]; rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have le : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lip : ∀ n, LipschitzWith (2*K) (fun x => shrink (e n) (f x)) := fun n =>
    (shrink_lip (e n)).comp hf
  have sub : ∀ n, tsupport (fun x => shrink (e n) (f x)) ⊆ {x | e n ≤ |f x|} := fun n => by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const hf.continuous.abs)
    by_contra h
    exact hx (shrink_zero (not_le.mp h).le)
  have sub' : ∀ n, {x | e n ≤ |f x|} ⊆ Ω := fun n x hx => by
    by_contra h
    have : e n ≤ |f x| := hx
    rw [h0 x h, abs_zero] at this
    exact absurd (pe n) (not_lt.mpr this)
  have comp : ∀ n, HasCompactSupport (fun x => shrink (e n) (f x)) := fun n =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (b.subset ((sub n).trans (sub' n)))
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |f x| ≤ B := by
    have cf : HasCompactSupport f := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (b.closure.subset
        (closure_mono fun x hx => ?_))
      by_contra h; exact hx (h0 x h)
    exact cf.exists_bound_of_continuous hf.continuous
  refine Rep.lim hΩ (fun n => compact_rep hΩ o (lip n) (comp n) ((sub n).trans (sub' n)))
    (C := max (B+1) (2*K)) (fun n x => ?_) (fun n x => ?_)
    hf.continuous.aestronglyMeasurable (measurable_gradient f).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_) (ae_restrict_of_ae ?_)
  · refine le_trans ?_ (le_max_left _ _)
    have := shrink_dist (pe n).le (f x)
    have k := abs_add_le (shrink (e n) (f x) - f x) (f x)
    rw [sub_add_cancel] at k
    rw [Real.norm_eq_abs]
    linarith [hB x, le1 n]
  · refine le_trans ?_ (le_max_right _ _)
    rw [norm_gradient]
    exact_mod_cast norm_fderiv_le_of_lipschitz ℝ (lip n)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => shrink_dist (pe n).le _) le
  · filter_upwards [zero_gradient hf] with x hx
    apply tendsto_const_nhds.congr'
    by_cases h : f x = 0
    · refine Eventually.of_forall fun n => ?_
      have : (fun y => shrink (e n) (f y)) =ᶠ[𝓝 x] fun _ => 0 := by
        have : ∀ᶠ y in 𝓝 x, |f y| < e n :=
          hf.continuous.abs.continuousAt.eventually_lt continuousAt_const (by simpa [h] using pe n)
        exact this.mono fun y hy => shrink_zero hy.le
      rw [hx h]
      simp [gradient, this.fderiv_eq]
    · filter_upwards [le.eventually_lt_const (abs_pos.mpr h)] with n hn
      obtain ⟨c, hc⟩ := shrink_big hn (pe n).le
      have : (fun y => shrink (e n) (f y)) =ᶠ[𝓝 x] fun y => f y - c :=
        hf.continuous.continuousAt.eventually hc
      simp [gradient, this.fderiv_eq, fderiv_sub_const]

end Arche.Lessons.GeoPlane.Lipschitz
