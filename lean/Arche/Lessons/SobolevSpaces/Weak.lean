import Arche.Lessons.SobolevSpaces.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Completeness, density of test functions, and the estimate for differences.
The lemmas on local means and on cutting off are used again for Rellich's theorem and for traces.
-/

namespace Arche.Lessons.SobolevSpaces.Weak
open MeasureTheory Filter Topology Set Arche.Lessons.SobolevSpaces.Basic
open scoped ENNReal ContDiff Gradient Convolution

variable {n : ℕ} {U : Set (E n)} {p : ℝ≥0∞}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Jensen's inequality for the power `p ≥ 1` and a mean. -/
lemma jensen {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {F : β → ℝ≥0∞} (hF : AEMeasurable F ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ y, F y ∂ν) ^ q ≤ ∫⁻ y, F y ^ q ∂ν := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have c := Real.HolderConjugate.conjExponent hq
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν c hF (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, measure_univ] at h
  calc _ ≤ ((∫⁻ y, F y ^ q ∂ν) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h (by linarith)
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]

omit [NormedSpace ℝ Y] in
/-- A function that is bounded by a mean of functions of norm at most `δ` has norm at most `δ`:
Jensen's inequality, and then the order of the two integrals is changed. -/
lemma mean_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [SFinite μ]
    {ν : Measure β} [IsProbabilityMeasure ν] (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {Z : Type*} [NormedAddCommGroup Z]
    {u : α → Y} (hu : AEStronglyMeasurable u μ) {G : α → β → Z}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν)) {δ : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ∫⁻ y, ‖G x y‖ₑ ∂ν)
    (b : ∀ᵐ y ∂ν, eLpNorm (fun x => G x y) p μ ≤ δ) : eLpNorm u p μ ≤ δ := by
  have p0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have q1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have q0 : 0 < p.toReal := by linarith
  have key : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≤ δ ^ p.toReal := by
    calc _ ≤ ∫⁻ x, ∫⁻ y, ‖G x y‖ₑ ^ p.toReal ∂ν ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [h, hG.prodMk_left] with x hx mx
          exact (ENNReal.rpow_le_rpow hx q0.le).trans (jensen mx.eNorm q1)
      _ = ∫⁻ y, ∫⁻ x, ‖G x y‖ₑ ^ p.toReal ∂μ ∂ν :=
          lintegral_lintegral_swap (hG.eNorm.pow_const _)
      _ ≤ ∫⁻ _, δ ^ p.toReal ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [b, hG.prod_swap.prodMk_left] with y hy my
          change AEStronglyMeasurable (fun x => G x y) μ at my
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' my] at hy
          have := ENNReal.rpow_le_rpow hy q0.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel q0.ne', ENNReal.rpow_one] at this
      _ = _ := by simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' hu]
  calc _ ≤ (δ ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow key (by positivity)
    _ = δ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel q0.ne', ENNReal.rpow_one]

/-- Step 2. Translations are continuous in `L^p`. -/
lemma translate [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E n → Y} (hf : MemLp f p volume) :
    Tendsto (fun h : E n => eLpNorm (fun x => f (x + h) - f x) p volume) (𝓝 0) (𝓝 0) := by
  have p1 : 1 ≤ p := Fact.out
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' (by simp)).ne'
  obtain ⟨g, gc, hg, cg, mg⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp' hε3
  -- the continuous function
  have small : ∀ᶠ h in 𝓝 (0 : E n), eLpNorm (fun x => g (x + h) - g x) p volume ≤ ε / 3 := by
    let K := Metric.cthickening 1 (tsupport g)
    have hK : IsCompact K := gc.isCompact.cthickening
    have mK : volume K ^ (p.toReal)⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
    obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ volume K ^ (p.toReal)⁻¹ * ENNReal.ofReal c ≤ ε / 3 := by
      have t : Tendsto (fun c : ℝ => volume K ^ (p.toReal)⁻¹ * ENNReal.ofReal c) (𝓝[>] 0) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := volume K ^ (p.toReal)⁻¹)
          (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0))) (.inr mK)
        simpa using this.mono_left nhdsWithin_le_nhds
      exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        (t.eventually_le_const (pos_iff_ne_zero.mpr hε3))).exists
    have uc := gc.uniformContinuous_of_continuous cg
    obtain ⟨d, d0, hd⟩ := Metric.uniformContinuous_iff.mp uc c c0
    filter_upwards [Metric.ball_mem_nhds (0 : E n) (lt_min d0 one_pos)] with h hh
    have h1 : ‖h‖ < d := (mem_ball_zero_iff.mp hh).trans_le (min_le_left _ _)
    have h2 : ‖h‖ < 1 := (mem_ball_zero_iff.mp hh).trans_le (min_le_right _ _)
    have cc : Continuous fun x => g (x + h) - g x := by fun_prop
    have sup : Function.support (fun x => g (x + h) - g x) ⊆ K := by
      intro x hx
      by_contra k
      have a : g x = 0 := image_eq_zero_of_notMem_tsupport fun m =>
        k (Metric.self_subset_cthickening _ m)
      have b : g (x + h) = 0 := image_eq_zero_of_notMem_tsupport fun m =>
        k (Metric.mem_cthickening_of_dist_le x (x + h) 1 _ m (by simpa using h2.le))
      exact hx (by simp [a, b])
    rw [← eLpNorm_restrict_eq_of_support_subset cc.aestronglyMeasurable sup]
    refine (eLpNorm_le_of_ae_bound (C := c) cc.aestronglyMeasurable (.of_forall fun x => ?_)).trans
      (by simpa using hc)
    rw [← dist_eq_norm]
    exact (hd (by simpa [dist_eq_norm] using h1)).le
  filter_upwards [small] with h hh
  have mp : MeasurePreserving (fun x : E n => x + h) := measurePreserving_add_right volume h
  have e : (fun x => f (x + h) - f x) =
      (fun x => (f - g) (x + h)) + ((fun x => g (x + h) - g x) + (g - f)) := by
    ext x; simp
  have m1 := (hf.sub mg).comp_measurePreserving mp
  have m2 := (mg.comp_measurePreserving mp).sub mg
  rw [e]
  calc _ ≤ _ + _ := eLpNorm_add_le p1
    _ ≤ _ + (_ + _) := by
          gcongr
          exact eLpNorm_add_le p1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
          gcongr
          · exact (eLpNorm_comp_measurePreserving (hf.sub mg).aestronglyMeasurable mp).trans_le hg
          · rw [eLpNorm_sub_comm]; exact hg
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- The local mean of `f` with the weight `ρ_ε`, a normalised bump. -/
noncomputable def mean (φ : ContDiffBump (0 : E n)) (f : E n → Y) (x : E n) : Y :=
  ∫ y, φ.normed volume y • f (x - y)

lemma mean_eq (φ : ContDiffBump (0 : E n)) (f : E n → Y) :
    mean φ f = φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := rfl

lemma mean_smooth (φ : ContDiffBump (0 : E n)) {f : E n → Y} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mean φ f) := by
  rw [mean_eq]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left
    (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hf

lemma mean_int (φ : ContDiffBump (0 : E n)) {f : E n → Y} (hf : LocallyIntegrable f volume)
    (x : E n) : Integrable (fun y => φ.normed volume y • f (x - y)) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed hf x

/-- The estimate of step 3. The mean of `f` is as near to `f` as the translates of `f` are. -/
lemma mean_sub_le [CompleteSpace Y] [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (φ : ContDiffBump (0 : E n))
    {f : E n → Y} (hf : MemLp f p volume) {δ : ℝ≥0∞}
    (h : ∀ y : E n, ‖y‖ < φ.rOut → eLpNorm (fun x => f (x - y) - f x) p volume ≤ δ) :
    eLpNorm (mean φ f - f) p volume ≤ δ := by
  have p1 : 1 ≤ p := Fact.out
  have li := hf.locallyIntegrable p1
  let ν : Measure (E n) := volume.withDensity fun y => ENNReal.ofReal (φ.normed volume y)
  have mρ : Measurable fun y => ENNReal.ofReal (φ.normed volume y) :=
    φ.continuous_normed.measurable.ennreal_ofReal
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
        (.of_forall fun y => φ.nonneg_normed y), φ.integral_normed, ENNReal.ofReal_one]⟩
  have ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have meas : AEStronglyMeasurable (Function.uncurry fun x y => f (x - y) - f x)
      ((volume : Measure (E n)).prod ν) := by
    have a : AEStronglyMeasurable (fun z : E n × E n => f (z.1 - z.2)) (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (a.mono_ac (Measure.AbsolutelyContinuous.rfl.prod ac)).sub hf.aestronglyMeasurable.comp_fst
  refine mean_le p1 hp' ((mean_smooth φ li).continuous.aestronglyMeasurable.sub
    hf.aestronglyMeasurable) meas (.of_forall fun x => ?_) ?_
  · have e : (mean φ f - f) x = ∫ y, φ.normed volume y • (f (x - y) - f x) := by
      simp only [smul_sub]
      rw [integral_sub (mean_int φ li x) (φ.integrable_normed.smul_const _), integral_smul_const,
        φ.integral_normed, one_smul]
      rfl
    rw [e, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ mρ.aemeasurable
      (.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [eNorm_smul, Real.eNorm_of_nonneg (φ.nonneg_normed y)]
    rfl
  · rw [ae_withDensity_iff mρ]
    refine .of_forall fun y hy => h y ?_
    by_contra k
    have : y ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq]; simpa using k
    exact hy (by simp [Function.notMem_support.mp this])

/-- Derivatives of means are means of weak derivatives, at all points whose distance from the
complement of `U` is more than the radius of the mean. -/
lemma grad_mean [Fact (1 ≤ p)] (φ : ContDiffBump (0 : E n)) {f : E n → ℝ} {g : E n → E n}
    (hf : MemLp f p volume) (hg : MemLp g p volume)
    (w : ∀ i, WeakDeriv U i f (fun x => g x i)) {x : E n} (hx : Metric.closedBall x φ.rOut ⊆ U) :
    ∇ (mean φ f) x = mean φ g x := by
  have p1 : 1 ≤ p := Fact.out
  have li := hf.locallyIntegrable p1
  ext i
  let ψ : E n → ℝ := fun z => φ.normed volume (x - z)
  have tψ : tsupport ψ ⊆ Metric.closedBall x φ.rOut := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    have : x - z ∈ Function.support (φ.normed volume) := hz
    rw [φ.support_normed_eq, mem_ball_zero_iff] at this
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact this.le
  have hψ : IsTest U ψ := by
    refine ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id), ?_, tψ.trans hx⟩
    exact (isCompact_closedBall x φ.rOut).of_isClosed_subset (isClosed_tsupport _) tψ
  have dψ (z : E n) : partial' i ψ z = - fderiv ℝ (φ.normed volume) (x - z) (unit i) := by
    have a : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (x - z)) (x - z) :=
      ((φ.contDiff_normed (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
    have := a.comp z ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    rw [partial', show ψ = φ.normed volume ∘ fun z => x - z from rfl]
    erw [this.fderiv]
    simp
  have c1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed (n := 1)
  have l : ∇ (mean φ f) x i = ∫ t, fderiv ℝ (φ.normed volume) t (unit i) * f (x - t) := by
    have d := φ.hasCompactSupport_normed (μ := (volume : Measure (E n)))
      |>.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) c1 li x
    rw [grad_apply, partial', mean_eq, d.fderiv]
    have ex := (φ.hasCompactSupport_normed (μ := (volume : Measure (E n))) |>.fderiv ℝ)
      |>.convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL (E n))
        (c1.continuous_fderiv one_ne_zero) li x
    rw [convolution_def, ContinuousLinearMap.integral_apply ex]
    simp [ContinuousLinearMap.precompL_apply]
  have r : mean φ g x i = ∫ y, φ.normed volume y * g (x - y) i := by
    have := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).integral_comp_comm
      (mean_int φ (hg.locallyIntegrable p1) x)
    simpa [mean] using this.symm
  rw [l, r, ← integral_sub_left_eq_self _ volume x,
    ← integral_sub_left_eq_self (fun y => φ.normed volume y * g (x - y) i) volume x]
  have k := w i ψ hψ
  rw [(hψ.pderiv i).setIntegral, hψ.setIntegral] at k
  simp only [dψ, mul_neg, integral_neg, neg_inj] at k
  simp only [sub_sub_cancel]
  simpa [ψ, mul_comm] using k

omit [NormedSpace ℝ Y] in
/-- Dominated convergence to zero in `L^p`. -/
lemma dominated {α : Type*} [MeasurableSpace α] {μ : Measure α} (hp' : p ≠ ⊤)
    {F : ℕ → α → Y} {w : α → Y} (hw : MemLp w p μ) (hF : ∀ j, AEStronglyMeasurable (F j) μ)
    (b : ∀ j x, ‖F j x‖ ≤ ‖w x‖) (l : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (F j) p μ) atTop (𝓝 0) := by
  by_cases p0 : p = 0
  · subst p0
    simp [eLpNorm_exponent_zero (hF _)]
  have q0 : 0 < p.toReal := ENNReal.toReal_pos p0 hp'
  have t : Tendsto (fun j => ∫⁻ x, ‖F j x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖w x‖ₑ ^ p.toReal)
      (fun j => (hF j).eNorm.pow_const _) (fun j => .of_forall fun x => ?_)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top p0 hp' hw.eLpNorm_lt_top).ne
      (.of_forall fun x => ?_)
    · exact ENNReal.rpow_le_rpow ((by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (b j x))) q0.le
    · have := ((l x).eNorm).ennrpow_const p.toReal
      simpa [q0] using this
  have := t.ennrpow_const (1 / p.toReal)
  simp only [lintegral_zero, one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr q0)] at this
  refine this.congr fun j => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' (hF j), one_div]

/-- Cutting off: a smooth function on the space that has a finite norm in `W^{1,p}(U)` is a limit
of test functions in this norm. -/
lemma cutoff [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {u : E n → ℝ} (su : ContDiff ℝ ∞ u)
    (hu : MemLp u p (volume.restrict U)) (hg : MemLp (∇ u) p (volume.restrict U)) :
    ∃ φ : ℕ → E n → ℝ, (∀ j, IsTest univ (φ j)) ∧ SobTendsto U p φ (fun j => ∇ (φ j)) u (∇ u) := by
  have p1 : 1 ≤ p := Fact.out
  let χ : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  let r : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have r0 (j : ℕ) : 0 < r j := by positivity
  have rl : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let c : ℕ → E n → ℝ := fun j x => χ (r j • x)
  have sc (j : ℕ) : ContDiff ℝ ∞ (c j) := χ.contDiff.comp (contDiff_const_smul (r j))
  have cl (x : E n) : ∀ᶠ j in atTop, c j x = 1 := by
    have : Tendsto (fun j => r j • x) atTop (𝓝 0) := by simpa using rl.smul_const x
    filter_upwards [this.eventually (Metric.closedBall_mem_nhds (0 : E n) one_pos)] with j hj
    exact χ.one_of_mem_closedBall hj
  have cb (j : ℕ) (x : E n) : ‖c j x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [χ.nonneg (x := r j • x)], by linarith [χ.le_one (x := r j • x)]⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖fderiv ℝ χ x‖ ≤ C :=
    (χ.contDiff (n := 1).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have dc (j : ℕ) (x : E n) : ‖∇ (c j) x‖ ≤ r j * C := by
    have a : HasFDerivAt χ (fderiv ℝ χ (r j • x)) (r j • x) :=
      ((χ.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
    have b := a.comp x ((hasFDerivAt_id x).const_smul (r j))
    rw [norm_grad, show c j = χ ∘ fun x => r j • x from rfl]
    erw [b.fderiv]
    rw [ContinuousLinearMap.comp_smul, norm_smul, Real.norm_of_nonneg (r0 j).le]
    exact mul_le_mul_of_nonneg_left (by simpa using hC _) (r0 j).le
  have cut {Z : Type _} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {w : E n → Z}
      (hw : MemLp w p (volume.restrict U)) :
      Tendsto (fun j => eLpNorm (fun x => (c j x - 1) • w x) p (volume.restrict U)) atTop (𝓝 0) :=
    dominated hp' hw
      (fun j => ((sc j).continuous.sub continuous_const).aestronglyMeasurable.smul
        hw.aestronglyMeasurable)
      (fun j x => by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (cb j x))
      fun x => tendsto_const_nhds.congr' <| (cl x).mono fun j hj => by simp [hj]
  refine ⟨fun j x => c j x * u x, fun j => ⟨(sc j).mul su, ?_, subset_univ _⟩,
    sobTendsto_iff.mpr ⟨?_, ?_⟩⟩
  · exact HasCompactSupport.mul_right
      (χ.hasCompactSupport.comp_smul (r0 j).ne')
  · refine (cut hu).congr fun j => ?_
    congr 1; ext x; simp [sub_mul]
  · have e (j : ℕ) : ∇ (fun x => c j x * u x) - ∇ u =
        (fun x => (c j x - 1) • ∇ u x) + fun x => u x • ∇ (c j) x := by
      ext x i
      have a : HasFDerivAt (c j) (fderiv ℝ (c j) x) x :=
        ((sc j).differentiable (by simp) x).hasFDerivAt
      have b : HasFDerivAt u (fderiv ℝ u x) x := (su.differentiable (by simp) x).hasFDerivAt
      have k := (a.mul b).fderiv
      simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        grad_apply, smul_eq_mul]
      rw [partial', show (fun x => c j x * u x) = c j * u from rfl, k]
      simp [partial']
      ring
    have m1 (j : ℕ) : AEStronglyMeasurable (fun x => (c j x - 1) • ∇ u x) (volume.restrict U) :=
      ((sc j).continuous.sub continuous_const).aestronglyMeasurable.smul hg.aestronglyMeasurable
    have m2 (j : ℕ) : AEStronglyMeasurable (fun x => u x • ∇ (c j) x) (volume.restrict U) :=
      hu.aestronglyMeasurable.smul (continuous_grad ((sc j).of_le (by simp))).aestronglyMeasurable
    have t2 : Tendsto (fun j => eLpNorm (fun x => u x • ∇ (c j) x) p (volume.restrict U))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun j => ENNReal.ofReal (r j * C) * eLpNorm u p (volume.restrict U)) ?_
        (fun _ => zero_le) fun j => ?_
      · have : Tendsto (fun j => ENNReal.ofReal (r j * C)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (rl.mul_const C)
        simpa using ENNReal.Tendsto.mul_const this (.inr hu.eLpNorm_ne_top)
      · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (m2 j) (.of_forall fun x => ?_) p
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (dc j x) (norm_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (cut hg).add t2) (fun _ => zero_le) fun j => ?_
    simp only [e j]
    exact eLpNorm_add_le p1

/-- To be a limit of test functions it is enough to be near to some of them. -/
lemma seq_of_eps {V : Set (E n)} {f : E n → ℝ} {g : E n → E n}
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ φ, IsTest V φ ∧ sobNorm U p (φ - f) (∇ φ - g) ≤ ε) :
    ∃ φ : ℕ → E n → ℝ, (∀ j, IsTest V (φ j)) ∧ SobTendsto U p φ (fun j => ∇ (φ j)) f g := by
  choose φ a b using fun j : ℕ => h ((j : ℝ≥0∞) + 1)⁻¹ (by simp)
  refine ⟨φ, a, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) b⟩
  have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using this

lemma sobNorm_triangle (hp : 1 ≤ p) {f f' f'' : E n → ℝ} {g g' g'' : E n → E n} :
    sobNorm U p (f - f'') (g - g'') ≤
      sobNorm U p (f - f') (g - g') + sobNorm U p (f' - f'') (g' - g'') := by
  have a := eLpNorm_add_le (f := f - f') (g := f' - f'') (μ := volume.restrict U) hp
  have b := eLpNorm_add_le (f := g - g') (g := g' - g'') (μ := volume.restrict U) hp
  rw [sub_add_sub_cancel] at a b
  calc _ ≤ _ := add_le_add a b
    _ = _ := by unfold sobNorm; ring

/-- Bumps of any small radius. -/
noncomputable def bump (n : ℕ) (r : ℝ) (h : 0 < r) : ContDiffBump (0 : E n) :=
  ⟨r / 2, r, by linarith, by linarith⟩

/-- Local means converge in `L^p`. -/
lemma mean_near [CompleteSpace Y] [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E n → Y}
    (hf : MemLp f p volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ d > 0, ∀ φ : ContDiffBump (0 : E n), φ.rOut ≤ d → eLpNorm (mean φ f - f) p volume ≤ ε := by
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff_ball.mp
    ((translate hp' hf).eventually_le_const (pos_iff_ne_zero.mpr hε))
  refine ⟨d, d0, fun φ h => mean_sub_le hp' φ hf fun y hy => ?_⟩
  simpa [sub_eq_add_neg] using hd (-y) (by simpa using hy.trans_le h)

lemma mean_memLp [CompleteSpace Y] [Fact (1 ≤ p)] {f : E n → Y} (hf : MemLp f p volume)
    {φ : ContDiffBump (0 : E n)} (h : eLpNorm (mean φ f - f) p volume ≠ ⊤) :
    MemLp (mean φ f) p volume := by
  have p0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  simpa using ((memLp_iff_eLpNorm_of_ne_zero p0).mpr (lt_top_iff_ne_top.mpr h)).add hf

/-- Step 1, part (a): `W^{1,p}(U)` is complete. A Cauchy sequence converges together with its
gradients in `L^p`, and the limit of the gradients is the gradient of the limit. -/
theorem complete [Fact (1 ≤ p)] : CompleteSpace (Sob U p) := by
  refine IsClosed.completeSpace_coe (hs := IsSeqClosed.isClosed fun u v hu huv => ?_)
  have a := (WithLp.continuous_fst _ _ _).tendsto v |>.comp huv
  have b := (WithLp.continuous_snd _ _ _).tendsto v |>.comp huv
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at a b
  exact HasGrad.of_limit hu (Lp.memLp _) (Lp.memLp _) (sobTendsto_iff.mpr ⟨a, b⟩)

/-- Step 3, part (b): test functions are dense in `W^{1,p}(ℝⁿ)`. -/
theorem dense [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E n → ℝ} {g : E n → E n}
    (h : HasGrad univ p f g) : HasGrad0 univ p f g := by
  refine ⟨h, seq_of_eps fun ε hε => ?_⟩
  have hf : MemLp f p volume := by simpa using h.fun_mem
  have hg : MemLp g p volume := by simpa using h.grad_mem
  have p1 : 1 ≤ p := Fact.out
  let η := min (ε / 4) 1
  have η0 : η ≠ 0 := by simp [η, hε]
  have ηt : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨d, d0, hd⟩ := mean_near hp' hf η0
  obtain ⟨d', d0', hd'⟩ := mean_near hp' hg η0
  let φ := bump n (min d d') (lt_min d0 d0')
  have a := hd φ (min_le_left _ _)
  have b := hd' φ (min_le_right _ _)
  have e : ∇ (mean φ f) = mean φ g := by
    ext1 x
    exact grad_mean φ hf hg h.weak (subset_univ _)
  have mf := mean_memLp hf (ne_top_of_le_ne_top ηt a)
  have mg := mean_memLp hg (ne_top_of_le_ne_top ηt b)
  obtain ⟨ψ, tψ, lψ⟩ := cutoff (U := univ) hp' (mean_smooth φ (hf.locallyIntegrable p1))
    (by simpa using mf) (by simpa [e] using mg)
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp lψ (ε / 2) (ENNReal.half_pos hε)).exists
  refine ⟨ψ j, tψ j, ?_⟩
  calc _ ≤ _ := sobNorm_triangle (f' := mean φ f) (g' := ∇ (mean φ f)) p1
    _ ≤ ε / 2 + (ε / 4 + ε / 4) := by
          refine add_le_add hj (add_le_add ?_ ?_)
          · simpa using a.trans (min_le_left _ _)
          · simpa [e] using b.trans (min_le_left _ _)
    _ = ε := by
          rw [show ε / 4 + ε / 4 = ε / 2 by
            rw [← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
            exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp), ENNReal.add_halves]

/-- Step 4 for test functions: integrate the derivative over the segment from `x` to `x + h`. -/
lemma difference_test (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E n → ℝ} (hf : IsTest univ f) (h : E n) :
    eLpNorm (fun x => f (x + h) - f x) p volume ≤ ‖h‖ₑ * eLpNorm (∇ f) p volume := by
  have cg : Continuous (∇ f) := continuous_grad (hf.smooth.of_le (by simp))
  have cf := hf.smooth.continuous
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  refine mean_le (ν := ν) (G := fun x s => ‖h‖ • ∇ f (x + s • h)) hp hp'
    (by fun_prop : Continuous fun x => f (x + h) - f x).aestronglyMeasurable
    (by fun_prop : Continuous (Function.uncurry fun (x : E n) (s : ℝ) =>
      ‖h‖ • ∇ f (x + s • h))).aestronglyMeasurable
    (.of_forall fun x => ?_) (.of_forall fun s => ?_)
  · have d (s : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + s • h) h) s := by
      have a := (hf.smooth.differentiable (by simp) (x + s • h)).hasFDerivAt
      have b : HasDerivAt (fun s : ℝ => x + s • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add x
      exact a.comp_hasDerivAt s b
    have cd : Continuous fun s : ℝ => fderiv ℝ f (x + s • h) h :=
      ((hf.smooth.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => d s) (cd.intervalIntegrable _ _)
    simp only [one_smul, zero_smul, add_zero] at ftc
    rw [← ftc, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
    rw [eNorm_smul, eNorm_norm, mul_comm, ← ofReal_norm (∇ f _), norm_grad, ofReal_norm]
    exact ContinuousLinearMap.le_opENorm _ _
  · have mp : MeasurePreserving (fun x : E n => x + s • h) := measurePreserving_add_right volume _
    have := eLpNorm_const_smul_le (c := ‖h‖) (f := fun x => ∇ f (x + s • h)) (p := p)
      (μ := (volume : Measure (E n)))
    rw [eNorm_norm] at this
    refine this.trans (mul_le_mul_right ?_ _)
    exact (eLpNorm_comp_measurePreserving cg.aestronglyMeasurable mp).le

/-- Step 4, part (c): the estimate for differences. -/
theorem difference [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E n → ℝ} {g : E n → E n}
    (hfg : HasGrad univ p f g) (h : E n) :
    eLpNorm (fun x => f (x + h) - f x) p volume ≤ ‖h‖ₑ * eLpNorm g p volume := by
  have p1 : 1 ≤ p := Fact.out
  obtain ⟨φ, tφ, l⟩ := (dense hp' hfg).limit
  have hf : MemLp f p volume := by simpa using hfg.fun_mem
  have hg : MemLp g p volume := by simpa using hfg.grad_mem
  have l1 : Tendsto (fun j => eLpNorm (φ j - f) p volume) atTop (𝓝 0) := by simpa using l.fst
  have l2 : Tendsto (fun j => eLpNorm (∇ (φ j) - g) p volume) atTop (𝓝 0) := by simpa using l.snd
  have mp : MeasurePreserving (fun x : E n => x + h) := measurePreserving_add_right volume h
  have lim : Tendsto (fun j => eLpNorm (φ j - f) p volume +
      (‖h‖ₑ * (eLpNorm (∇ (φ j) - g) p volume + eLpNorm g p volume) +
        eLpNorm (φ j - f) p volume)) atTop (𝓝 (0 + (‖h‖ₑ * (0 + eLpNorm g p volume) + 0))) :=
    l1.add ((ENNReal.Tendsto.const_mul (l2.add tendsto_const_nhds) (.inr eNorm_ne_top)).add l1)
  simp only [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  have mφ : MemLp (φ j) p volume := (tφ j).memLp _
  have e : (fun x => f (x + h) - f x) =
      (fun x => (f - φ j) (x + h)) + ((fun x => φ j (x + h) - φ j x) + (φ j - f)) := by
    ext x; simp
  have m1 := (hf.sub mφ).comp_measurePreserving mp
  have m2 := (mφ.comp_measurePreserving mp).sub mφ
  rw [e]
  calc _ ≤ _ + _ := eLpNorm_add_le p1
    _ ≤ _ := by
          refine add_le_add ?_ ((eLpNorm_add_le p1).trans (add_le_add_left ?_ _))
          · rw [eLpNorm_sub_comm (φ j)]
            exact (eLpNorm_comp_measurePreserving (hf.sub mφ).aestronglyMeasurable mp).le
          · refine (difference_test p1 hp' (tφ j) h).trans (mul_le_mul_right ?_ _)
            have := eLpNorm_add_le (f := ∇ (φ j) - g) (g := g) (μ := volume) p1
            rwa [sub_add_cancel] at this

/-- ana.sobolev.weak.proof. For `1 ≤ p < ∞`: (a) `W^{1,p}(U)` is complete; (b) test functions are
dense in `W^{1,p}(ℝⁿ)`; (c) `‖f(· + h) - f‖_p ≤ |h| ‖∇f‖_p`. -/
theorem weak [Fact (1 ≤ p)] (hp' : p ≠ ⊤) :
    (∀ U : Set (E n), IsOpen U → CompleteSpace (Sob U p)) ∧
    (∀ f g, HasGrad (univ : Set (E n)) p f g →
      ∃ φ : ℕ → E n → ℝ, (∀ j, IsTest univ (φ j)) ∧ SobTendsto univ p φ (fun j => ∇ (φ j)) f g) ∧
    (∀ f g, HasGrad (univ : Set (E n)) p f g → ∀ h : E n,
      eLpNorm (fun x => f (x + h) - f x) p volume ≤ ‖h‖ₑ * eLpNorm g p volume) :=
  ⟨fun _ _ => complete, fun _ _ h => (dense hp' h).limit, fun _ _ h => difference hp' h⟩

end Arche.Lessons.SobolevSpaces.Weak
