import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Parabolas
open Filter Topology

noncomputable def f (x y : ℝ) := (y - x^2)*(y-2*x^2)

theorem lines :
    (∀ m x : ℝ, m ≠ 0 → 0 < |x| → |x| < |m|/2 → 0 < f x (m*x)) ∧
    (∀ x, f x 0 = 2*x^4) ∧ (∀ y, f 0 y = y^2) ∧
    (∀ x, f x (3*x^2/2) = -x^4/4) := by
  refine ⟨?_,fun x => by unfold f; ring,fun y => by unfold f; ring,fun x => by unfold f; ring⟩
  intro m x hm hx h
  rw [show f x (m*x) = x^2 * ((m-x)*(m-2*x)) by unfold f; ring]
  apply mul_pos (sq_pos_of_ne_zero (abs_pos.mp hx))
  rcases lt_or_gt_of_ne hm with a|a
  · rw [abs_of_neg a] at h
    exact mul_pos_of_neg_of_neg (by linarith [neg_le_abs x]) (by linarith [neg_le_abs x])
  · rw [abs_of_pos a] at h
    exact mul_pos (by linarith [le_abs_self x]) (by linarith [le_abs_self x])

theorem common {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) {d : ℝ} (hd : 0 < d)
    (h : ∀ u : E, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < d → g 0 < g (t • u)) :
    (∀ᶠ x in 𝓝[≠] (0:E), g 0 < g x) ∧
    ∀ p : ℝ, 0 < p → p < Real.pi/2 →
      let b := Real.sin p / (2 * Real.cos p ^ 2)
      (∀ t : ℝ, 0 < t → t < b → 0 < f (t*Real.cos p) (t*Real.sin p)) ∧
      (∀ t : ℝ, b < t → t < 2*b → f (t*Real.cos p) (t*Real.sin p) < 0) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:E) hd)]
      with x hx hxd
    have hp := norm_pos_iff.mpr (show x ≠ 0 from hx)
    have unit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
    simpa [smul_smul,hp.ne'] using h _ unit ‖x‖ hp (by simpa [Metric.mem_ball] using hxd)
  · intro p hp hp'
    have c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hp'⟩
    have s := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
    have den : 0 < 2 * Real.cos p ^ 2 := by positivity
    dsimp only
    constructor
    · intro t ht htb
      have h1 := (lt_div_iff₀ den).mp htb
      unfold f
      apply mul_pos <;> nlinarith [mul_lt_mul_of_pos_left h1 ht, sq_nonneg (t*Real.cos p)]
    · intro t ht htb
      have ht0 : 0 < t := lt_trans (by positivity) ht
      rw [← mul_div_assoc] at htb
      have h1 := (lt_div_iff₀ den).mp htb
      have h2 := (div_lt_iff₀ den).mp ht
      unfold f
      apply mul_neg_of_pos_of_neg <;> nlinarith [mul_lt_mul_of_pos_left h1 ht0,
        mul_lt_mul_of_pos_left h2 ht0]

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Parabolas
