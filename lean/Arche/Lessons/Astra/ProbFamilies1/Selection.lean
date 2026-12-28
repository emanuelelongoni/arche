import Mathlib

namespace Arche.Lessons.Astra.ProbFamilies1.Selection

theorem changeShare {q s₀ s₁ p : ℝ} (hp : 0 < q) (hq : q < 1)
    (hs : 0 < s₀) (hr : 0 < s₁) (h : 0 < p) (k : p < 1) :
    ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < t₁ ∧ t₁ ≤ 1 ∧
      p*t₁/(p*t₁+(1-p)*t₀) = q*s₁/(q*s₁+(1-q)*s₀) ∧
      (p ≠ q → Real.log (p/(1-p)) ≠ Real.log (q/(1-q))) := by
  have pq := sub_pos.mpr hq
  have pp := sub_pos.mpr k
  let r := min ((1-p) / ((1-q)*s₀)) (p / (q*s₁))
  have pos : 0 < r := by unfold r; positivity
  let t₀ := r * ((1-q)*s₀) / (1-p)
  let t₁ := r * (q*s₁) / p
  refine ⟨t₀,t₁,by unfold t₀; positivity,?_,by unfold t₁; positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ pp,one_mul]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  · rw [div_le_iff₀ h,one_mul]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · unfold t₀ t₁
    rw [mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ pp.ne',← mul_add,
      mul_div_mul_left _ _ pos.ne']
  · intro diff eq
    have odds := Real.log_injOn_pos (show p/(1-p) ∈ Set.Ioi 0 from div_pos h pp)
      (show q/(1-q) ∈ Set.Ioi 0 from div_pos hp pq) eq
    exact diff (by linarith [(div_eq_div_iff pp.ne' pq.ne').mp odds])

end Arche.Lessons.Astra.ProbFamilies1.Selection
