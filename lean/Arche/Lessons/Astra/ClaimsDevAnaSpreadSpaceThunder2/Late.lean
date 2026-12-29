import Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Plane
import Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Kernel
import Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Ends

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Late
open MeasureTheory Filter Topology Real Metric Plane

lemma double_ratio (u : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun t => t * u t) atTop (𝓝 a)) :
    Tendsto (fun t => u (2*t) / u t) atTop (𝓝 (1/2)) := by
  have h2 := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have l := (h2.div h ha.ne').div_const 2
  rw [div_self ha.ne'] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (2*t*u (2*t))/(t*u t)/2 = _
  by_cases z : u t = 0
  · simp [z]
  field_simp

lemma plane_ratio {c : ℝ} (hc : 0 < c) (x : E) {g : E → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g)
    (hn : ∀ y, 0 ≤ g y) (hp : ∃ y, 0 < g y) :
    Tendsto (fun t => sound g c x (2*t) / sound g c x t) atTop (𝓝 (1/2)) := by
  let f := fun y => g (x+y)
  have hf : Continuous f := by unfold f; fun_prop
  have hfs : HasCompactSupport f := hs.comp_homeomorph (Homeomorph.addLeft x)
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hfs
  obtain ⟨z,hz⟩ := hp
  have hz' : f (z-x) ≠ 0 := by simpa [f] using hz.ne'
  have pos := integral_pos_of_integrable_nonneg_ne_zero hf hi (fun _ => hn _) hz'
  let F := fun t : ℝ => fun y : E => t / √(c^2*t^2-‖y‖^2) * f y
  have bound : ∀ᶠ t : ℝ in atTop, ∀ᵐ y ∂volume, ‖F t y‖ ≤ 2/c * f y := by
    filter_upwards [eventually_gt_atTop (0:ℝ), Ends.inside (half_pos hc) 0 hfs] with t ht h
    refine ae_of_all _ fun y => ?_
    by_cases hy : f y = 0
    · simp [F,hy]
    have hb := not_not.mp (mt (h y) hy)
    rw [mem_ball,dist_zero_right] at hb
    have hfy : 0 ≤ f y := hn _
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F t y by unfold F; positivity)]
    exact mul_le_mul_of_nonneg_right (Kernel.bound hc ht (norm_nonneg y) (by linarith)) hfy
  have L : Tendsto (fun t => ∫ y, F t y) atTop (𝓝 (∫ y, 1/c * f y)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y => 2/c * f y)
      (Eventually.of_forall fun t => by apply Measurable.aestronglyMeasurable; unfold F; fun_prop) bound (hi.const_mul _)
      (ae_of_all _ fun y => (Kernel.limit c ‖y‖ hc).mul_const (f y))
  rw [integral_const_mul] at L
  apply double_ratio (sound g c x) (a := 1/(2*π*c) * (1/c * ∫ y, f y)) (by positivity)
  refine (L.const_mul _).congr' ?_
  filter_upwards [Ends.inside hc 0 hfs] with t ht
  unfold sound
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    change f y / _ = 0
    rw [ht y hy,zero_div]),mul_left_comm t,← integral_const_mul t]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  unfold F f
  ring

theorem long_after {c : ℝ} (hc : 0 < c) :
    (∀ (x : ℝ) (g : ℝ → ℝ), Continuous g → HasCompactSupport g →
      (∀ y, 0 ≤ g y) → (∃ y, 0 < g y) →
      Tendsto (fun t => Ends.line c x g (2*t) / Ends.line c x g t) atTop (𝓝 1)) ∧
    (∀ (x : E) (g : E → ℝ), Continuous g → HasCompactSupport g →
      (∀ y, 0 ≤ g y) → (∃ y, 0 < g y) →
      Tendsto (fun t => sound g c x (2*t) / sound g c x t) atTop (𝓝 (1/2))) ∧
    (∀ (x : Ends.E) (g : Ends.E → ℝ), HasCompactSupport g →
      ∀ (μ : Measure Ends.S) [IsProbabilityMeasure μ],
      (∀ᶠ t in atTop, Ends.space c x g μ t = 0) ∧
      Tendsto (fun t => Ends.space c x g μ (2*t) / Ends.space c x g μ t) atTop (𝓝 0)) :=
  ⟨fun x _ hg hs hn hp => (Ends.long_after_line hc x hg hs hn hp).2.2,
   fun x _ => plane_ratio hc x, fun x _ hs μ _ => Ends.long_after_space hc x hs μ⟩

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Late
