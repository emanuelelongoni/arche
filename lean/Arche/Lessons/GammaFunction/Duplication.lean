import Mathlib

open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Duplication

noncomputable def F (x : ℝ) :=
  (2:ℝ)^(x-1) / √π * Gamma (x/2) * Gamma ((x+1)/2)

lemma positive {x : ℝ} (hx : 0 < x) : 0 < F x :=
  mul_pos (mul_pos (div_pos (rpow_pos_of_pos two_pos _) (sqrt_pos.2 pi_pos))
    (Gamma_pos_of_pos (by positivity))) (Gamma_pos_of_pos (by positivity))

lemma expand {x : ℝ} (hx : 0 < x) :
    log (F x) = (x-1)*log 2 - log (√π) + log (Gamma (x/2)) + log (Gamma ((x+1)/2)) := by
  have hp := Gamma_pos_of_pos (show 0 < x/2 by positivity)
  have hq := Gamma_pos_of_pos (show 0 < (x+1)/2 by positivity)
  unfold F
  rw [log_mul (by positivity) hq.ne', log_mul (by positivity) hp.ne',
    log_div (by positivity) (by positivity), log_rpow two_pos]

lemma convex : ConvexOn ℝ (Ioi 0) (log ∘ F) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  have hz : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  have h := convexOn_log_Gamma.2 (x := x/2) (y := y/2) (show 0 < x/2 by positivity)
    (show 0 < y/2 by positivity) ha hb hab
  have k := convexOn_log_Gamma.2 (x := (x+1)/2) (y := (y+1)/2) (show 0 < (x+1)/2 by positivity)
    (show 0 < (y+1)/2 by positivity) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul] at h k ⊢
  rw [expand hz, expand hx, expand hy,
    show (a*x+b*y)/2 = a*(x/2)+b*(y/2) by ring,
    show (a*x+b*y+1)/2 = a*((x+1)/2)+b*((y+1)/2) by linarith]
  linarith [congrArg (fun t => t * log 2) hab, congrArg (fun t => t * log (√π)) hab]

lemma one : F 1 = 1 := by
  unfold F
  rw [sub_self, rpow_zero, Gamma_one_half_eq, show (1+1:ℝ)/2 = 1 by norm_num,
    Gamma_one, div_mul_cancel₀ _ (by positivity), mul_one]

lemma step {x : ℝ} (hx : 0 < x) : F (x+1) = x * F x := by
  unfold F
  rw [show (x+1+1)/2 = x/2+1 by ring, Gamma_add_one (by positivity),
    show x+1-1 = x-1+1 by ring, rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  ring

/-- ana.gamma.duplication.proof via uniqueness at twice the argument. -/
theorem duplication {x : ℝ} (hx : 0 < x) :
    Gamma x * Gamma (x+1/2) = (2:ℝ)^(1-2*x) * √π * Gamma (2*x) := by
  have h : F (2*x) = Gamma (2*x) := eq_Gamma_of_log_convex convex step positive one (show 0 < 2*x by positivity)
  rw [← h, F, show 2*x/2 = x by ring, show (2*x+1)/2 = x+1/2 by ring,
    show 1-2*x = -(2*x-1) by ring, rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have hp := rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (2*x-1)
  have hs := sqrt_pos.2 pi_pos
  field_simp

end Arche.Lessons.GammaFunction.Duplication
