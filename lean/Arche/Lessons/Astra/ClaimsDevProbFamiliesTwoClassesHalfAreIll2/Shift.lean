import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll2.Shift

open Real

noncomputable def odds (p : ℝ) : ℝ := p / (1 - p)

private lemma logisticOdds (z : ℝ) : odds (sigmoid z) = exp z := by
  rw [odds, ← sigmoid_neg, ← sigmoid_mul_rexp_neg, exp_neg]
  field_simp [ne_of_gt (sigmoid_pos z)]

/-- At each x, the population shares p and 1-p are retained with probabilities
1000r and r, respectively. The conditional share among those retained is given. -/
theorem what_carries_over (p : ℝ → ℝ) (r a' b : ℝ)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hr : 0 < r) (_hr' : 1000 * r ≤ 1)
    (study : ∀ x, (1000 * r * p x) / (1000 * r * p x + r * (1 - p x)) =
      sigmoid (a' + b * x)) :
    let a := a' - log 1000
    a' = a + log 1000 ∧
    (∀ x, odds (sigmoid (a' + b * x)) = 1000 * odds (p x)) ∧
    (∀ x, p x = sigmoid (a + b * x)) ∧
    (∀ x, p x < sigmoid (a' + b * x)) ∧
    (∀ x, odds (p (x + 1)) = exp b * odds (p x)) ∧
    (b ≠ 0 → p (-a' / b) < 1 / 2 ∧ ∀ x, p x = 1 / 2 ↔ x = -a / b) ∧
    (b = 0 → ∀ x y, p x = p y) := by
  let a := a' - log 1000
  have shift (x : ℝ) : p x = sigmoid (a + b * x) := by
    have nonneg := (hp x).1
    have pos : 0 < 1000 * r * p x + r * (1 - p x) := by
      nlinarith [mul_nonneg hr.le nonneg]
    have h := study x
    rw [sigmoid_def, ← one_div, div_eq_div_iff pos.ne' (by positivity)] at h
    rw [sigmoid_def, ← one_div, eq_div_iff (by positivity),
      show -(a + b * x) = log 1000 + -(a' + b * x) by unfold a; ring,
      exp_add, exp_log (by norm_num : (0 : ℝ) < 1000)]
    apply mul_left_cancel₀ hr.ne'
    linarith
  have smaller (x : ℝ) : p x < sigmoid (a' + b * x) := by
    rw [shift, sigmoid_lt_iff]
    unfold a
    linarith [log_pos (show (1 : ℝ) < 1000 by norm_num)]
  refine ⟨by dsimp [a]; ring, ?_, shift, smaller, ?_, ?_, ?_⟩
  · intro x
    rw [shift, logisticOdds, logisticOdds,
      show a' + b * x = log 1000 + (a + b * x) by unfold a; ring,
      exp_add, exp_log (by norm_num : (0 : ℝ) < 1000)]
  · intro x
    rw [shift, shift, logisticOdds, logisticOdds, ← exp_add]
    congr 1
    ring
  · intro hb
    constructor
    · have h := smaller (-a' / b)
      rw [show a' + b * (-a' / b) = 0 by field_simp; ring, sigmoid_zero] at h
      simpa only [one_div] using h
    · intro x
      rw [shift, one_div, ← sigmoid_zero, sigmoid_inj, eq_div_iff hb]
      constructor <;> intro he <;> linarith
  · intro hb x y
    rw [shift, shift, hb]
    simp

end Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll2.Shift
