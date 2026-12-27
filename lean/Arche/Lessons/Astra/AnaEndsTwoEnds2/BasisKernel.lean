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

#check isCompactOperator_iff_image_closedBall_subset_compact
#check isCompact_iff_isSeqCompact
#check real_inner_self_eq_norm_sq
#check RCLike.inner_apply
#check Lp.norm_rpow_eq_integral_norm_rpow
#check Lp.norm_rpow_eq_integral_norm_rpow'
#check Lp.norm_sq_eq_integral
