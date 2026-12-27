import Arche.Lessons.HilbertSpaces.Weak
import Arche.Lessons.HilbertSpaces.KernelOperator
import Arche.Lessons.HilbertSpaces.CompactOperators

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisKernel
open Set MeasureTheory Filter Topology
open Arche.Lessons.HilbertSpaces KernelOperator
open scoped InnerProductSpace ComplexConjugate

noncomputable section
abbrev μ (a b : ℝ) := volume.restrict (Icc a b)
abbrev H (a b : ℝ) := Lp ℂ 2 (μ a b)
variable {a b : ℝ} {k : ℝ × ℝ → ℂ}

lemma mem (ck : ContinuousOn k (Icc a b ×ˢ Icc a b)) :
    MemLp k 2 ((μ a b).prod (μ a b)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ck
  apply MemLp.of_bound (C := M)
  · rw [μ, Measure.prod_restrict]
    exact ck.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  · rw [μ, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
    exact hM x hx

def T (ck : ContinuousOn k (Icc a b ×ˢ Icc a b)) : H a b →L[ℂ] H a b := op k (mem ck)

lemma symmetric (ck : ContinuousOn k (Icc a b ×ˢ Icc a b))
    (hs : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, k (s,x) = conj (k (x,s))) :
    (T ck).toLinearMap.IsSymmetric := by
  intro f g
  symm
  refine KernelOperator.symmetric (mem ck) ?_ g f
  rw [μ, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  exact hs x.1 hx.1 x.2 hx.2

lemma smoothing (ck : ContinuousOn k (Icc a b ×ˢ Icc a b)) (ab : a < b) (f : H a b) :
    ContinuousOn (fun x => ∫ s in a..b, k (x,s) * f s) (Icc a b) ∧
    T ck f =ᵐ[μ a b] (fun x => ∫ s in a..b, k (x,s) * f s) := by
  simp_rw [intervalIntegral.integral_of_le ab.le, ← integral_Icc_eq_integral_Ioc]
  refine ⟨?_, op_apply (mem ck) f⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ck
  intro x hx
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ a b)
    (fun s => M * ‖f s‖) ?_ ?_ (((Lp.memLp f).integrable (by norm_num)).norm.const_mul M) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have h : ContinuousOn (fun s => k (y,s)) (Icc a b) :=
      ck.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hy,hs⟩)
    exact (h.aestronglyMeasurable measurableSet_Icc).mul (Lp.memLp f).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (y,s) ⟨hy,hs⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h : ContinuousOn (fun y => k (y,s)) (Icc a b) :=
      ck.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy,hs⟩)
    exact (h x hx).mul_const (f s)

/-- Evaluation against the conjugate row turns weak convergence into pointwise
convergence and gives an integrable common majorant on the finite interval. -/
private lemma rows (ck : ContinuousOn k (Icc a b ×ˢ Icc a b)) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, ∃ r : H a b, ‖r‖ ≤ C ∧
      ∀ f : H a b, value (μ a b) k f x = ⟪r,f⟫_ℂ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ck
  refine ⟨(measureUnivNNReal (μ a b) : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * |M|, ?_⟩
  intro x hx
  let r (s : ℝ) := conj (k (x,s))
  have h : ContinuousOn r (Icc a b) :=
    Complex.continuous_conj.comp_continuousOn
      (ck.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx,hs⟩)
  have bound : ∀ᵐ s ∂μ a b, ‖r s‖ ≤ |M| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [r] using (hM (x,s) ⟨hx,hs⟩).trans (le_abs_self M)
  have m : MemLp r 2 (μ a b) := MemLp.of_bound
    (h.aestronglyMeasurable measurableSet_Icc) |M| bound
  refine ⟨m.toLp r, Lp.norm_le_of_ae_bound (abs_nonneg _) ?_, ?_⟩
  · filter_upwards [bound, m.coeFn_toLp] with s hs he
    rwa [he]
  intro f
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with s he
  rw [RCLike.inner_apply,he]
  simp [r,mul_comm]

lemma subseq (ck : ContinuousOn k (Icc a b ×ˢ Icc a b)) (u : ℕ → H a b)
    (c : ℝ) (h : ∀ n, ‖u n‖ ≤ c) :
    ∃ x : H a b, ‖x‖ ≤ c ∧ ∃ d : ℕ → ℕ, StrictMono d ∧
      Tendsto (fun n => T ck (u (d n))) atTop (𝓝 (T ck x)) := by
  obtain ⟨d,hd,x,weak⟩ := Weak.weak (𝕜 := ℂ) u c h
  have nc := (norm_nonneg _).trans (h 0)
  have hx : ‖x‖ ≤ c := by
    have t := le_of_tendsto' (weak x).norm (fun n =>
      (norm_inner_le_norm x (u (d n))).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))
    rw [inner_self_eq_norm_sq_to_K,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)] at t
    nlinarith
  refine ⟨x,hx,d,hd,?_⟩
  obtain ⟨C,hC⟩ := rows ck
  let F (n : ℕ) := T ck (u (d n)) - T ck x
  have e : ∀ᵐ s ∂μ a b, ∀ n, F n s = value (μ a b) k (u (d n)) s - value (μ a b) k x s := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_sub (T ck (u (d n))) (T ck x),
        op_apply (mem ck) (u (d n)), op_apply (mem ck) x] with s hs e1 e2
    unfold F T at *
    rw [hs,Pi.sub_apply,e1,e2]
  have conv : Tendsto (fun n => ∫ s, ‖F n s‖^2 ∂μ a b) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ a b)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (C*c + C*c)^2)
      (fun n => (((Lp.memLp (F n)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable))
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [e,ae_restrict_mem measurableSet_Icc] with s es hs
      obtain ⟨r,hr,eq⟩ := hC s hs
      rw [Real.norm_of_nonneg (sq_nonneg _), es,eq,eq]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
        ((norm_inner_le_norm _ _).trans ?_))
      · exact mul_le_mul hr (h _) (norm_nonneg _) ((norm_nonneg r).trans hr)
      · exact mul_le_mul hr hx (norm_nonneg _) ((norm_nonneg r).trans hr)
    · filter_upwards [e,ae_restrict_mem measurableSet_Icc] with s es hs
      obtain ⟨r,_,eq⟩ := hC s hs
      simp_rw [es,eq]
      simpa using ((weak r).sub_const ⟪r,x⟫_ℂ).norm.pow 2
  have norm_eq (n) : (∫ s, ‖F n s‖^2 ∂μ a b) = ‖F n‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) (F n) (F n)).symm
  simp_rw [norm_eq,integral_zero] at conv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq, F] using conv.sqrt

theorem compact (ck : ContinuousOn k (Icc a b ×ˢ Icc a b)) : IsCompactOperator (T ck) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one).mpr
    ⟨_,isCompact_iff_isSeqCompact.mpr ?_,Subset.rfl⟩
  intro f hf
  choose u hu eu using hf
  obtain ⟨x,hx,d,hd,t⟩ := subseq ck u 1 (fun n => by simpa [Metric.mem_closedBall] using hu n)
  exact ⟨T ck x,⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩,d,hd,
    t.congr' (Eventually.of_forall fun n => eu (d n))⟩

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisKernel
