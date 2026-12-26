import Mathlib.Analysis.Oscillation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Oscillations
open Filter Set Metric Topology
open scoped Classical

noncomputable def f (x : ℝ) : ℝ := if x < 0 then 0 else if x = 0 then 5 else 2 + x

noncomputable def g (x : ℝ) : ℝ := if Irrational x then -1 else 3

/-- An eventual bound gives the upper estimate. When every window contains
both endpoints as values, the lower estimate matches it. -/
private theorem extremes (h : ℝ → ℝ) (x a b : ℝ) (ab : a ≤ b)
    (bound : ∀ᶠ y in 𝓝 x, h y ∈ Icc a b)
    (ends : ∀ l r, l < x → x < r →
      (∃ y ∈ Ioo l r, h y = a) ∧ (∃ y ∈ Ioo l r, h y = b)) :
    oscillation h x = ENNReal.ofReal (b - a) := by
  refine le_antisymm ?_ ?_
  · rw [← Real.ediam_Icc]
    exact biInf_le ediam (show Icc a b ∈ (𝓝 x).map h from bound)
  · apply le_iInf₂
    intro S hS
    obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_map.mp hS)
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := ends l r hl hr
    have low : a ∈ S := eu ▸ (show h u ∈ S from sub hu)
    have high : b ∈ S := ev ▸ (show h v ∈ S from sub hv)
    simpa [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ab)] using
      edist_le_ediam_of_mem high low

theorem three_oscillations :
    oscillation f 0 = 5 ∧ oscillation f 1 = 0 ∧ oscillation g (√2) = 4 ∧
    ContinuousAt f 1 ∧ ∀ x : ℝ, oscillation g x = 4 := by
  have hc : ContinuousAt f 1 := by
    refine (show ContinuousAt (fun x : ℝ => 2 + x) 1 by fun_prop).congr ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [f, not_lt.mpr hx.le, hx.ne']
  have hg (x : ℝ) : oscillation g x = 4 := by
    have eq := extremes g x (-1) 3 (by norm_num) (by
      filter_upwards with y
      unfold g
      split <;> norm_num) (by
      intro l r hl hr
      obtain ⟨q,hq⟩ := exists_rat_btwn (hl.trans hr)
      obtain ⟨z,hz,hzr⟩ := exists_irrational_btwn (hl.trans hr)
      have rat : ¬ Irrational (q : ℝ) := fun h => h ⟨q, rfl⟩
      exact ⟨⟨z,hzr,by simp [g,hz]⟩,⟨q,hq,by simp [g,rat]⟩⟩)
    norm_num at eq
    exact eq
  refine ⟨?_, hc.oscillation_eq_zero, hg _, hc, hg⟩
  have eq := extremes f 0 0 5 (by norm_num) (by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 3 by norm_num)] with y hy
    simp only [f, mem_Icc]
    split_ifs <;> constructor <;> linarith) (by
    intro l r hl hr
    obtain ⟨z,lz,z0⟩ := exists_between hl
    exact ⟨⟨z,⟨lz,z0.trans hr⟩,by simp [f,z0]⟩,⟨0,⟨hl,hr⟩,by simp [f]⟩⟩)
  norm_num at eq
  exact eq

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Oscillations
