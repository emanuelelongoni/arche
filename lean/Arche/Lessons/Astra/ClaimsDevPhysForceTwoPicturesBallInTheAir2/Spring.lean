import Arche.Lessons.Astra.AnaRates1.Swing

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Spring
open Real Arche.Lessons.Astra.AnaRates1.Swing

theorem spring_second_picture (w : ℝ) (hw : 0 < w) (period : 2*π/w = 4) :
    (∀ (v : ℝ), Solves w 3 v 0 (motion w 3 v) ∧
      ∀ x, Solves w 3 v 0 x → x = motion w 3 v ∧
      x 1 = v/w ∧ x 2 = -3 ∧ x 5 = v/w ∧ x 6 = -3) ∧
    (∀ T : ℝ, T = 1 ∨ T = 5 → Function.Bijective (fun v => motion w 3 v T)) ∧
    (∀ T : ℝ, T = 2 ∨ T = 6 → ∀ v, motion w 3 v T = -3 ∧
      ∃ u, motion w 3 u T = motion w 3 v T ∧ motion w 3 u ≠ motion w 3 v) := by
  have eq : w = π/2 := by linarith [(div_eq_iff hw.ne').mp period]
  have values (v : ℝ) : motion w 3 v 1 = v/w ∧ motion w 3 v 2 = -3 ∧
      motion w 3 v 5 = v/w ∧ motion w 3 v 6 = -3 := by
    rw [eq]
    simp only [motion, mul_one, show π/2*2 = π by ring,
      show π/2*5 = π/2 + 2*π by ring, show π/2*6 = π + 2*π by ring,
      cos_add_two_pi, sin_add_two_pi, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi]
    norm_num
  refine ⟨fun v => ⟨solution hw 3 v, fun x hx => ?_⟩, ?_, ?_⟩
  · have e := unique hw (solution hw 3 v) hx
    exact ⟨e, e.symm ▸ values v⟩
  · intro T h
    have e : (fun v => motion w 3 v T) = fun v => v/w := by
      funext v
      rcases h with rfl|rfl
      · exact (values v).1
      · exact (values v).2.2.1
    rw [e]
    exact ⟨fun a b hab => (div_left_inj₀ hw.ne').mp hab, fun y => ⟨y*w, mul_div_cancel_right₀ _ hw.ne'⟩⟩
  · intro T h v
    have e (u : ℝ) : motion w 3 u T = -3 := by
      rcases h with rfl|rfl
      · exact (values u).2.1
      · exact (values u).2.2.2
    refine ⟨e v, v+1, (e _).trans (e v).symm, fun h => ?_⟩
    have hv := congrFun h 1
    rw [(values _).1, (values _).1, div_left_inj₀ hw.ne'] at hv
    linarith

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Spring
