import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne2.Balance

/-- A terminal speed is the nonnegative solution of the balance equation. -/
def terminal (C g m d ρ v : ℝ) : Prop :=
  0 ≤ v ∧ m*g = C*ρ*d^2*v^2

theorem certificate {C g m d ρ : ℝ} (hc : 0 < C) (hd : 0 < d) (hr : 0 < ρ)
    (base : terminal C g m d ρ 12) :
    (∀ v, terminal C g (9*m) d ρ v ↔ v = 36) ∧
    (∀ v, terminal C g m (d/2) ρ v ↔ v = 24) ∧
    (∀ v, terminal C g m d (4*ρ) v ↔ v = 6) ∧
    (∀ v, terminal C g (4^3*m) (4*d) ρ v ↔ v = 24) := by
  have aux (M D R w : ℝ) (hp : 0 < C*R*D^2) (hw : 0 ≤ w)
      (he : M*g = C*R*D^2*w^2) (v : ℝ) : terminal C g M D R v ↔ v = w := by
    constructor
    · rintro ⟨hv, h⟩
      exact (sq_eq_sq₀ hv hw).mp (mul_left_cancel₀ hp.ne' (h.symm.trans he))
    · rintro rfl
      exact ⟨hw, he⟩
  refine ⟨aux _ _ _ _ (by positivity) (by norm_num) ?_,
          aux _ _ _ _ (by positivity) (by norm_num) ?_,
          aux _ _ _ _ (by positivity) (by norm_num) ?_,
          aux _ _ _ _ (by positivity) (by norm_num) ?_⟩
  all_goals linarith only [base.2]

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne2.Balance
