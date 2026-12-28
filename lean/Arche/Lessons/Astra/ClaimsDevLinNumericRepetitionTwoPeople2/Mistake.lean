import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Mistake

theorem one_mistake {E : Type*} [NormedAddCommGroup E] (G : E →+ E)
    (hG : ∀ x, ‖G x‖ ≤ 1/2 * ‖x‖) (c : E) (x y : ℕ → E) (k : ℕ)
    (h : ‖y k - x k‖ = 1)
    (hx : ∀ n ≥ k, x (n+1) = G (x n) + c)
    (hy : ∀ n ≥ k, y (n+1) = G (y n) + c) :
    (∀ n ≥ k, y (n+1) - x (n+1) = G (y n - x n)) ∧
    ‖y (k+10) - x (k+10)‖ ≤ 1/1024 ∧
    (∃ f : ℝ → ℝ, (∀ t, f t = 1/2 * t) ∧ (∀ t, |f t| ≤ 1/2 * |t|) ∧ |f^[10] 1 - f^[10] 0| = 1/1024) := by
  have step (n : ℕ) (hn : k ≤ n) : y (n+1) - x (n+1) = G (y n - x n) := by
    rw [hx n hn, hy n hn, add_sub_add_right_eq_sub, map_sub]
  have bound (m : ℕ) : ‖y (k+m) - x (k+m)‖ ≤ (1/2:ℝ)^m := by
    induction m with
    | zero => simp [h]
    | succ m ih =>
      rw [← Nat.add_assoc, step _ (by omega),pow_succ']
      exact (hG _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  refine ⟨step,(bound 10).trans (by norm_num),fun t => 1/2*t,fun _ => rfl,?_,?_⟩
  · intro t
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  · norm_num [Function.iterate_succ_apply]

end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Mistake
