import Arche.Lessons.ComplexAnalysis.Removable

open Arche.Lessons.ComplexAnalysis.Removable
open Filter Metric Set Function
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare2.Holes

lemma near : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ball (0:ℂ) 1 \ {0} :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin

theorem little (f : ℂ → ℂ) (df : DifferentiableOn ℂ f (ball 0 1 \ {0}))
    (bound : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ 1 / Real.sqrt ‖z‖) :
    BoundedNear f 0 ∧
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ EqOn F f (ball 0 1 \ {0})) ∧
    HasDerivAt (fun z => z^2 * f z) 0 0 := by
  let h := fun z => z^2 * f z
  have dh : HasDerivAt h 0 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have lim : Tendsto (fun z : ℂ => Real.sqrt ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_id.norm.sqrt.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds)
    apply squeeze_zero_norm' _ lim
    filter_upwards [near] with z hz
    have zn : z ≠ 0 := hz.2
    have zp := norm_pos_iff.mpr zn
    have sp := Real.sqrt_pos.mpr zp
    have e := bound z zp (by simpa using hz.1)
    rw [slope_def_field,show h 0 = 0 by simp [h],sub_zero,sub_zero,
      show h z / z = z * f z by unfold h; field_simp, norm_mul]
    refine (mul_le_mul_of_nonneg_left e zp.le).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ sp,← pow_two,Real.sq_sqrt zp.le]
  have hol : DifferentiableOn ℂ h (ball 0 1) := by
    intro z hz
    by_cases e : z = 0
    · subst z; exact dh.differentiableAt.differentiableWithinAt
    have d := df.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz,e⟩)
    exact ((differentiableAt_id.pow 2).mul d).differentiableWithinAt
  let F := dslope (dslope h 0) 0
  have dF : DifferentiableOn ℂ F (ball 0 1) := fun z hz =>
    (((hol.analyticAt (isOpen_ball.mem_nhds hz)).dslope 0).dslope 0).differentiableAt.differentiableWithinAt
  have same : EqOn F f (ball 0 1 \ {0}) := by
    intro z hz
    have zn : z ≠ 0 := hz.2
    unfold F
    rw [dslope_of_ne _ zn, slope_def_field, dslope_same,dh.deriv,sub_zero,
      dslope_of_ne _ zn,slope_def_field,show h 0 = 0 by simp [h],sub_zero,sub_zero]
    unfold h
    field_simp
  refine ⟨⟨‖F 0‖+1,?_⟩,⟨F,dF,same⟩,dh⟩
  have c := (dF.differentiableAt (ball_mem_nhds _ zero_lt_one)).continuousAt
  filter_upwards [near,(c.norm.eventually (gt_mem_nhds (lt_add_one ‖F 0‖))).filter_mono
    nhdsWithin_le_nhds] with z hz hb
  rw [← same hz]
  exact hb.le

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare2.Holes
