import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Schwarz

open Complex Metric Set

def Centre (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) ∧ f 0 = 0

private lemma closed {f : ℂ → ℂ} (h : Centre f) :
    MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
  rw [h.2.2]
  exact h.2.1.mono_right ball_subset_closedBall

private lemma half : (1/2 : ℂ) ∈ ball (0 : ℂ) 1 := by
  norm_num [mem_ball_zero_iff,norm_div]

private lemma second {f : ℂ → ℂ} (h : Centre f) (ho : 2 ≤ analyticOrderAt f 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ ‖z‖ ^ 2 := by
  have ha := h.1.analyticAt (ball_mem_nhds (0 : ℂ) one_pos)
  have hv : deriv f 0 = 0 := by
    by_contra hn
    rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h.2.2 hn] at ho
    norm_num at ho
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr h.1
  have hm : MapsTo (dslope f 0) (ball 0 1) (closedBall 0 1) := by
    intro y hy
    simpa [mem_closedBall_zero_iff] using norm_dslope_le_div_of_mapsTo_ball h.1 (closed h) hy
  have b := norm_le_norm_of_mapsTo_ball hd hm ((dslope_same f 0).trans hv)
    (mem_ball_zero_iff.mp hz)
  have eq : z * dslope f 0 z = f z := by simpa [h.2.2] using sub_smul_dslope f 0 z
  rw [← eq,norm_mul,sq]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

theorem how_far_from_the_centre :
    IsGreatest {s : ℝ | ∃ f, Centre f ∧ ‖f (1/2)‖ = s} (1/2) ∧
    IsGreatest {s : ℝ | ∃ f, Centre f ∧ 2 ≤ analyticOrderAt f 0 ∧ ‖f (1/2)‖ = s} (1/4) := by
  refine ⟨⟨⟨id,⟨differentiableOn_id,mapsTo_id _,rfl⟩,by norm_num [norm_div]⟩,?_⟩,
    ⟨⟨fun z => z^2,⟨by fun_prop,?_,by simp⟩,?_,by norm_num [norm_pow,norm_div]⟩,?_⟩⟩
  · rintro _ ⟨f,h,rfl⟩
    have hm := closed h
    rw [h.2.2] at hm
    simpa [norm_div] using norm_le_norm_of_mapsTo_ball h.1 hm h.2.2 (mem_ball_zero_iff.mp half)
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  · change 2 ≤ analyticOrderAt ((id : ℂ → ℂ) ^ 2) 0
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    norm_num
  · rintro _ ⟨f,h,ho,rfl⟩
    norm_num [norm_div] at *
    convert second h ho half using 1
    norm_num [norm_div]

theorem one_point_decides (f : ℂ → ℂ) (h : Centre f) (he : f (1/2) = I/2) :
    EqOn f (fun z => I*z) (ball 0 1) ∧ f (I/3) = -1/3 ∧
    f (I/3) ≠ I/3 ∧ f (I/3) ≠ 1/3 := by
  have hs : dslope f 0 (1/2) = I := by
    rw [dslope_of_ne _ (by norm_num),slope_def_module,smul_eq_mul,he,h.2.2]
    ring
  have eq : EqOn f (fun z => I*z) (ball 0 1) := by
    intro z hz
    rw [affine_of_mapsTo_ball_of_norm_dslope_eq_div h.1 (closed h) half
      (by rw [hs]; simp) hz,hs,h.2.2]
    simp [mul_comm]
  refine ⟨eq,?_⟩
  rw [eq (show I/3 ∈ ball (0:ℂ) 1 by norm_num [mem_ball_zero_iff,norm_div])]
  dsimp only
  rw [← mul_div_assoc,I_mul_I]
  refine ⟨rfl,fun e => ?_,fun e => ?_⟩ <;> have er := congrArg Complex.re e <;> norm_num [div_eq_mul_inv] at er

end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Schwarz
