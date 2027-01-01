import Arche.Developments.PackOfCards.Claim11

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Diverge
open Filter Arche.Developments.PackOfCards.Claim11

/-- Every tail of the absolute errors is unbounded, whatever the additive constant. -/
theorem unbounded (n : ℕ) (hn : 0 < n) (C : ℝ) :
    ∀ B : ℝ, ∀ N : ℕ, ∃ m ≥ N, B < |C + ∑ j ∈ Finset.range m,
      (bernoulli (2*(j+1)) : ℝ) / (2*((j:ℝ)+1) * (n:ℝ)^(2*(j+1)))| := by
  intro B N
  by_contra! h
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((sizes (show 0 < (n:ℝ) by positivity)).eventually (eventually_gt_atTop (2*B)))
  let j := M + N
  have big := hM (j+1) (by dsimp [j]; omega)
  have small := (abs_sub _ _).trans
    (add_le_add (h (j+1) (by dsimp [j]; omega)) (h j (by dsimp [j]; omega)))
  rw [Finset.sum_range_succ, ← add_assoc, add_sub_cancel_left, abs_div,
    abs_of_pos (by positivity : 0 < 2*((j:ℝ)+1) * (n:ℝ)^(2*(j+1))), ← two_mul] at small
  simp only [Nat.cast_add, Nat.cast_one] at big
  exact (not_lt.mpr small) big

end Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Diverge
