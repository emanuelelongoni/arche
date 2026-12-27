import Arche.Lessons.FourierPointwise.Jump

open Filter Topology Set
open Arche.Lessons.FourierPointwise Shared Kernel Gibbs Jump
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Excess

variable {δ : ℝ} {f : ℝ → ℝ}

def g (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 7 else if 1 ≤ x then 3 else f x

lemma interior {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : g f x = f x := by
  simp [g,not_le.mpr hx.1,not_le.mpr hx.2]

lemma regular (hf : Function.Periodic f 1) (hc : ContDiffOn ℝ 1 f (Ioo 0 1))
    (hd : 0 < δ) (hl : ∀ x ∈ Ico (-δ) 0, f x = 3) (hr : ∀ x ∈ Ioc (0:ℝ) δ, f x = 7) :
    ContDiffOn ℝ 1 (g f) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl|hx'
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (7:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hd,gt_mem_nhds (zero_lt_one (α := ℝ))] with y hy hy1
    rcases le_or_gt y 0 with h|h
    · simp [g,h]
    · exact (interior ⟨h,hy1⟩).trans (hr y ⟨h,hy.le⟩)
  rcases hx.2.eq_or_lt with rfl|hx''
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (3:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show 1-δ < 1 by linarith),lt_mem_nhds (zero_lt_one (α := ℝ))]
      with y hy hy0
    rcases le_or_gt 1 y with h|h
    · simp [g,h,not_le.mpr hy0]
    · rw [interior ⟨hy0,h⟩,← sub_add_cancel y 1,hf]
      exact hl _ ⟨by linarith,by linarith⟩
  · apply ContDiffAt.contDiffWithinAt
    apply (hc.contDiffAt (Ioo_mem_nhds hx' hx'')).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx' hx''] with y hy
    exact interior hy

#check Metric.tendstoUniformly_iff
#check TendstoUniformly.tendsto_at
#check ContDiffOn.exists_lipschitzOnWith
#check tendsto_of_tendsto_of_tendsto_of_le_of_le'
#check Complex.abs_re_le_norm
#check tendsto_order

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Excess
end
