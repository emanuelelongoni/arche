-- Series proof adapted from Mathlib.Analysis.Normed.Operator.Banach.
-- Copyright (c) 2019 Sébastien Gouëzel. Apache License 2.0.
import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.OpenMapping
open Finset (sum_range_succ)
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (f : E →L[𝕜] F)

private theorem approximate (surj : Surjective f) :
    ∃ C > 0, ∀ y, ∃ x, dist (f x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ := by
  let S (n : ℕ) := closure (f '' closedBall 0 ((n : ℝ)+1))
  have cover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n,subset_closure ⟨x,by simp; linarith,rfl⟩⟩
  obtain ⟨n,a,ha⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => show IsClosed (S n) from isClosed_closure) cover
  obtain ⟨ε,hε,H⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  refine ⟨2*(n+1)/r,by positivity,fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl|hy
  · exact ⟨0,by simp⟩
  have pos := norm_pos_iff.mpr hy
  let d : 𝕜 := ↑(r/‖y‖)
  have nd : ‖d‖ = r/‖y‖ := by simp [d,abs_of_pos hr]
  have nz : d ≠ 0 := norm_pos_iff.mp (nd.symm ▸ div_pos hr pos)
  have mem : a + d • y ∈ ball a ε := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,nd,div_mul_cancel₀ _ pos.ne']
    exact half_lt_self hε
  obtain ⟨_,⟨u,hu,rfl⟩,bu⟩ := Metric.mem_closure_iff.mp (H mem) (r/4) (by positivity)
  obtain ⟨_,⟨v,hv,rfl⟩,bv⟩ := Metric.mem_closure_iff.mp (H (mem_ball_self hε)) (r/4) (by positivity)
  simp only [mem_closedBall,dist_zero_right] at hu hv
  rw [dist_eq_norm'] at bu bv
  have err : ‖f (u-v) - d • y‖ ≤ r/2 := by
    rw [map_sub,show f u - f v - d • y = f u - (a+d • y) - (f v-a) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨d⁻¹ • (u-v),?_,?_⟩
  · rw [dist_eq_norm,map_smul]
    conv_lhs => rhs; rhs; rw [← inv_smul_smul₀ nz y] -- factor the inverse
    rw [← smul_sub,norm_smul,norm_inv,nd]
    exact (mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ (r/‖y‖)⁻¹)).trans
      (by field_simp; linarith)
  · rw [norm_smul,norm_inv,nd]
    have b : ‖u-v‖ ≤ 2*(n+1 : ℝ) := (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (r/‖y‖)⁻¹)).trans
      (by field_simp; linarith)

variable [CompleteSpace E]

private theorem solve (surj : Surjective f) :
    ∃ C > 0, ∀ y, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨C, C0, hC⟩ := approximate f surj
  /- Second step of the proof: starting from `y`, we want an exact preimage of `y`. Let `g y` be
    the approximate preimage of `y` given by the first step, and `h y = y - f(g y)` the part that
    has no preimage yet. We will iterate this process, taking the approximate preimage of `h y`,
    leaving only `h^2 y` without preimage yet, and so on. Let `u n` be the approximate preimage
    of `h^n y`. Then `u` is a converging series, and by design the sum of the series is a
    preimage of `y`. This uses completeness of `E`. -/
  choose g hg using hC
  let h y := y - f (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  refine ⟨2 * C, by linarith, fun y => ?_⟩
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp only [one_div, one_mul, iterate_zero_apply, pow_zero, le_rfl]
    | succ n IH =>
      rw [iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u n := g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      C * ‖h^[n] y‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  let x := tsum u
  have x_ineq : ‖x‖ ≤ (2 * C) * ‖y‖ :=
    calc
      ‖x‖ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm sNu
      _ ≤ ∑' n, (1 / 2) ^ n * (C * ‖y‖) :=
        sNu.tsum_le_tsum ule <| Summable.mul_right _ summable_geometric_two
      _ = (∑' n, (1 / 2) ^ n) * (C * ‖y‖) := tsum_mul_right
      _ = 2 * C * ‖y‖ := by rw [tsum_geometric_two, mul_assoc]
  have fsumeq : ∀ n : ℕ, f (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp [f.map_zero]
    | succ n IH => rw [sum_range_succ, f.map_add, IH, iterate_succ_apply', sub_add]
  have : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 x) := su.hasSum.tendsto_sum_nat
  have L₁ : Tendsto (fun n => f (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (f x)) :=
    (f.continuous.tendsto _).comp this
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have feq : f x = y - 0 := tendsto_nhds_unique L₁ L₂
  rw [sub_zero] at feq
  exact ⟨x, feq, x_ineq⟩

/-- ana.measure.open-mapping.proof. Controlled solutions, openness and continuous inverse. -/
theorem openMapping (surj : Surjective f) :
    (∃ C > 0, ∀ y, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) ∧ IsOpenMap f ∧
    ∀ h : Bijective f, Continuous (LinearEquiv.ofBijective f.toLinearMap h).symm := by
  obtain ⟨C,hC,b⟩ := solve f surj
  refine ⟨⟨C,hC,b⟩,?_,?_⟩
  · intro U hU
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨ε/(C+1),by positivity,fun z hz => ?_⟩
    obtain ⟨w,hw,bw⟩ := b (z-f x)
    rw [mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity)] at hz
    refine ⟨x+w,sub ?_,by rw [map_add,hw,add_sub_cancel]⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    linarith [norm_nonneg (z-f x)]
  · intro h
    let g := (LinearEquiv.ofBijective f.toLinearMap h).symm
    refine (g.toLinearMap.mkContinuous C fun y => ?_).continuous
    obtain ⟨x,hx,bx⟩ := b y
    have e : g y = x := h.1 ((LinearEquiv.ofBijective f.toLinearMap h).apply_symm_apply y |>.trans hx.symm)
    exact e.symm ▸ bx


open _root_.MeasureTheory
open scoped unitInterval

abbrev embedding := ContinuousMap.toLp (E := ℝ) 1 (volume : Measure I) ℝ
abbrev identityMap := embedding.rangeRestrict

private theorem integralNorm (g : C(I,ℝ)) :
    ‖identityMap g‖ = ∫ x : I, |g x| := by
  change ‖embedding g‖ = _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure I) g] with x hx
  rw [show embedding g x = g x from hx,Real.norm_eq_abs]

def monomial (n : ℕ) : C(I,ℝ) := ⟨fun x => x.val ^ n,by fun_prop⟩

private theorem norms (n : ℕ) :
    ‖monomial n‖ = 1 ∧ ‖identityMap (monomial n)‖ = 1/((n:ℝ)+1) := by
  constructor
  · apply le_antisymm
    · apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro x
      change ‖x.val ^ n‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg x.property.1 _)]
      exact pow_le_one₀ x.property.1 x.property.2
    · simpa [monomial] using (monomial n).norm_coe_le_norm (1 : I)
  · rw [integralNorm]
    calc
      _ = ∫ x : I, x.val ^ n := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => abs_of_nonneg (pow_nonneg x.property.1 _)
      _ = ∫ x in (0:ℝ)..1, x ^ n := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
        exact integral_subtype measurableSet_Icc (fun x : ℝ => x ^ n)
      _ = _ := by simp [integral_pow]

/-- ana.measure.false-open-mapping.witness. The same functions with the integral norm. -/
theorem witness :
    (∀ g, ‖identityMap g‖ = ∫ x : I, |g x|) ∧ (∀ g, ‖identityMap g‖ ≤ ‖g‖) ∧
    Continuous identityMap ∧ Bijective identityMap ∧
    ¬ Continuous (invFun identityMap) ∧ ¬ CompleteSpace embedding.range := by
  have bound (g : C(I,ℝ)) : ‖identityMap g‖ ≤ ‖g‖ := by
    rw [integralNorm]
    have a : (∫ x : I, |g x|) ≤ ∫ _ : I, ‖g‖ :=
      integral_mono (g.continuous.abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun x => g.norm_coe_le_norm x
    simpa using a
  have bij : Bijective identityMap := by
    constructor
    · intro g k h
      have eq : embedding g = embedding k := congrArg Subtype.val h
      have ae (u : C(I,ℝ)) : embedding u =ᵐ[volume] u := ContinuousMap.coeFn_toLp _ _
      have a := ae g
      rw [eq] at a
      have b := a.symm.trans (ae k)
      let P := projIcc (0:ℝ) 1 zero_le_one
      have cp : Continuous P := continuous_projIcc
      have c : g ∘ P =ᵐ[volume.restrict I] k ∘ P := by
        rw [← map_comap_subtypeVal measurableSet_Icc]
        apply (MeasurableEmbedding.subtypeVal measurableSet_Icc).ae_map_iff.mpr
        filter_upwards [b] with x hx
        simpa [P,projIcc_of_mem _ x.property] using hx
      ext x
      have z := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one c
        (g.continuous.comp cp).continuousOn (k.continuous.comp cp).continuousOn x.property
      simpa [P,projIcc_of_mem _ x.property] using z
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
  have bad : ¬ Continuous (invFun identityMap) := by
    intro cont
    have lim : Tendsto (fun n => identityMap (monomial n)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,fun n => (norms n).2]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have a := (cont.tendsto _).comp lim
    have z : invFun identityMap 0 = 0 := by
      simpa only [map_zero] using leftInverse_invFun bij.1 0
    simp only [comp_def,leftInverse_invFun bij.1 _,z] at a
    have eq := tendsto_nhds_unique a.norm
      (show Tendsto (fun n => ‖monomial n‖) atTop (𝓝 1) by
        simp only [fun n => (norms n).1]; exact tendsto_const_nhds)
    simp at eq
  refine ⟨integralNorm,bound,identityMap.continuous,bij,bad,fun hc => bad ?_⟩
  have op := identityMap.isOpenMap bij.2
  rw [continuous_def]
  intro s hs
  rw [show invFun identityMap ⁻¹' s = identityMap '' s by
    ext y
    obtain ⟨x,rfl⟩ := bij.2 y
    rw [mem_preimage,leftInverse_invFun bij.1 x,bij.1.mem_set_image]]
  exact op s hs

end Arche.Lessons.MeasureTheory.OpenMapping
