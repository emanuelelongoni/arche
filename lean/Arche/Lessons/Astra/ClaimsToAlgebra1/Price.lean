import Mathlib
namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Price
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem certificate (h : ℕ → ℝ) (n : ℕ) (ε : ℝ) (hp : 0 ≤ ε) :
    IsGreatest {v : ℝ | ∃ e : ℕ → ℝ, (∀ j ≤ n, |e j| ≤ ε) ∧
      v = |∑ j ∈ Finset.range (n+1), h (n-j) * e j|}
      (ε * ∑ j ∈ Finset.range (n+1), |h j|) := by
  have rev : (∑ j ∈ Finset.range (n+1), |h (n-j)|) =
      ∑ j ∈ Finset.range (n+1), |h j| := by
    simpa using Finset.sum_range_reflect (fun j => |h j|) (n+1)
  constructor
  · let e := fun j => if 0 ≤ h (n-j) then ε else -ε
    refine ⟨e,fun j _ => ?_,?_⟩
    · unfold e; split <;> simp [abs_of_nonneg hp]
    have eq (j : ℕ) : h (n-j)*e j = ε*|h (n-j)| := by
      unfold e
      split
      · rw [abs_of_nonneg (by assumption),mul_comm]
      · rw [abs_of_neg (by linarith)]; ring
    simp_rw [eq, ← Finset.mul_sum, rev]
    rw [abs_of_nonneg (by positivity)]
  · rintro _ ⟨e,he,rfl⟩
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← rev,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (abs_nonneg _)

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Price
