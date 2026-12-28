import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Sum

/-- Errors start at zero and persist, with one new error added per step. -/
def boundAt (T h : ℝ) (n b : ℕ) : Prop :=
  T = n*h ∧ T/h*h^3 = T*h^2 ∧ T*h^2 = 1/b ∧
  (∀ e : ℕ → ℝ, e 0 = 0 → (∀ i < n, |e (i+1) - e i| ≤ h^3) → |e n| ≤ 1/b) ∧
  ∃ e : ℕ → ℝ, e 0 = 0 ∧ (∀ i < n, |e (i+1) - e i| ≤ h^3) ∧ |e n| = 1/b

lemma count (T h : ℝ) (n b : ℕ) (hp : 0 < h) (ht : T = n*h) (hb : T*h^2 = 1/b) :
    boundAt T h n b := by
  have eq : n*h^3 = 1/(b:ℝ) := by rw [← hb, ht]; ring
  refine ⟨ht, by field_simp, hb, ?_, ?_⟩
  · intro e hz hstep
    have est (i : ℕ) (hi : i ≤ n) : |e i| ≤ i*h^3 := by
      induction i with
      | zero => simp [hz]
      | succ i ih =>
        have a := abs_add_le (e (i+1) - e i) (e i)
        rw [sub_add_cancel] at a
        push_cast
        linarith [ih (by omega), hstep i hi]
    rw [← eq]
    exact est n le_rfl
  · refine ⟨fun i => i*h^3, by simp, ?_, by rw [abs_of_nonneg (by positivity)]; exact eq⟩
    intro i _
    push_cast
    rw [show ((i:ℝ) + 1)*h^3 - i*h^3 = h^3 by ring, abs_of_nonneg (by positivity)]

theorem add_them_up :
    boundAt 1 (1/10) 10 100 ∧ boundAt 1 (1/100) 100 10000 ∧ boundAt 4 (1/10) 40 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply count <;> norm_num

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Sum
