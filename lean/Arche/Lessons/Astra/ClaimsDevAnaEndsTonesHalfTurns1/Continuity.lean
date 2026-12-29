import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Tails

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Continuity
open Set Tails
noncomputable section

def J (x : ℝ) := ∑' n, j x n
def H (x : ℝ) := ∑' n, h x n
def det (x : ℝ) := Real.log 8 * J (x/7) * J (8*x/7) +
  2 * (H (x/7) * J (8*x/7) - J (x/7) * H (8*x/7))

theorem series : ContinuousOn J (Icc 0 94.95) ∧ ContinuousOn H (Icc 0 94.95) := by
  obtain ⟨u,v⟩ := tails 94.95 (by norm_num) (by norm_num)
  have le (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 94.95) : ‖j x n‖ ≤ ‖j 94.95 n‖ := by
    simp only [j, norm_div, norm_pow, norm_neg]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (by rw [Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 94.95)]
          exact hx.2) _) (by positivity)
  constructor
  · exact continuousOn_tsum (f := fun n x => j x n)
      (fun n => by unfold j; fun_prop) u.1.norm le
  · apply continuousOn_tsum (f := fun n x => h x n)
      (fun n => by unfold h j; fun_prop) v.1.norm
    intro n x hx
    simp only [h,norm_mul]
    exact mul_le_mul_of_nonneg_right (le n x hx) (norm_nonneg _)

theorem continuous_det : ContinuousOn det (Icc 0 83) := by
  have left : MapsTo (fun x : ℝ => x/7) (Icc 0 83) (Icc 0 94.95) := by
    intro x hx
    constructor <;> dsimp <;> linarith [hx.1,hx.2]
  have right : MapsTo (fun x : ℝ => 8*x/7) (Icc 0 83) (Icc 0 94.95) := by
    intro x hx
    constructor <;> dsimp <;> linarith [hx.1,hx.2]
  have a := series.1.comp (by fun_prop) left
  have b := series.2.comp (by fun_prop) left
  have c := series.1.comp (by fun_prop) right
  have d := series.2.comp (by fun_prop) right
  exact ((continuousOn_const.mul a).mul c).add
    (continuousOn_const.mul ((b.mul c).sub (a.mul d)))

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Continuity
