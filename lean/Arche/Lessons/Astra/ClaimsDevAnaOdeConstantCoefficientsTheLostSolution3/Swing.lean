import Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Resonance

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution3.Swing
open Real Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Resonance
noncomputable section

def position (w t : ℝ) := (cos (w*t) - cos t) / (1 - w^2)
def velocity (w t : ℝ) := (-sin (w*t) * w + sin t) / (1 - w^2)

theorem certificate (w : ℝ) (hw : 0 < w) (hne : w ≠ 1) :
    Solves (fun t => cos (w*t)) (position w) (velocity w) ∧
    position w 0 = 0 ∧ velocity w 0 = 0 ∧
    (∀ y v, Solves (fun t => cos (w*t)) y v → y 0 = 0 → v 0 = 0 →
      y = position w ∧ v = velocity w) ∧
    (∀ t, position w t = 2 * sin ((1+w)*t/2) * sin ((1-w)*t/2) / (1-w^2) ∧
      |position w t| ≤ 2 / |1-w^2|) := by
  have hn : 1 - w^2 ≠ 0 := by
    intro e
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp e).symm with h|h
    · exact hne h
    · linarith
  have sol : Solves (fun t => cos (w*t)) (position w) (velocity w) := by
    intro t
    have dw := (hasDerivAt_id' t).const_mul w
    constructor
    · convert (dw.cos.sub (hasDerivAt_cos t)).div_const (1-w^2) using 1
      · rfl
      · unfold velocity; ring
    · convert (((dw.sin.neg.mul_const w).add (hasDerivAt_sin t))).div_const (1-w^2) using 1
      · rfl
      · unfold position; field_simp; ring
  have a : position w 0 = 0 := by simp [position]
  have b : velocity w 0 = 0 := by simp [velocity]
  refine ⟨sol, a, b, ?_, fun t => ?_⟩
  · intro y v h hy hv
    have eq : y = position w := by
      funext t
      simpa [hy,hv,a,b] using difference h sol t
    subst y
    exact ⟨rfl, funext fun t => (h t).1.unique (sol t).1⟩
  · unfold position
    constructor
    · rw [cos_sub_cos, show (w*t + t)/2 = (1+w)*t/2 by ring,
        show (w*t - t)/2 = -((1-w)*t/2) by ring, sin_neg]
      ring
    · rw [abs_div]
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (w*t), abs_cos_le_one t])

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution3.Swing
