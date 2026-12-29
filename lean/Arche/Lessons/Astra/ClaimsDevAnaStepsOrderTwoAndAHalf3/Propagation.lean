import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf3.Propagation

theorem certificate (h L C p : ℝ) (hh : 0 < h) (hL : 0 < L) (hC : 0 ≤ C)
    (_hp : 0 ≤ p) (N : ℕ) (S : ℕ → ℝ → ℝ) (y z : ℕ → ℝ)
    (lip : ∀ k < N, ∀ x w, |S k x - S k w| ≤ (1+h*L)*|x-w|)
    (localError : ∀ k < N, |y (k+1) - S k (y k)| ≤ C*h^(p+1))
    (start : z 0 = y 0) (step : ∀ k < N, z (k+1) = S k (z k)) :
    ∀ k ≤ N, |y k - z k| ≤ C*h^p*(Real.exp (L*(N*h))-1)/L := by
  have geometric (k : ℕ) (hk : k ≤ N) :
      |y k - z k| * L ≤ C*h^p*((1+h*L)^k-1) := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have a := Nat.lt_of_succ_le hk
      rw [step k a]
      calc
        _ ≤ (|y (k+1) - S k (y k)| + |S k (y k) - S k (z k)|)*L :=
          mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) hL.le
        _ ≤ (C*h^(p+1) + (1+h*L)*|y k-z k|)*L :=
          mul_le_mul_of_nonneg_right (add_le_add (localError k a) (lip k a _ _)) hL.le
        _ = C*h^p*h*L + (1+h*L)*(|y k-z k| * L) := by rw [Real.rpow_add_one hh.ne']; ring
        _ ≤ C*h^p*h*L + (1+h*L)*(C*h^p*((1+h*L)^k-1)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih a.le) (by positivity))
        _ = _ := by rw [pow_succ]; ring
  intro k hk
  apply (le_div_iff₀ hL).mpr
  refine (geometric k hk).trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity))
  calc
    _ ≤ (Real.exp (h*L))^k := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (h*L)]) _
    _ = Real.exp (k*(h*L)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (L*(N*h)) := by
      apply Real.exp_le_exp.mpr
      rw [show L*(N*h) = (N:ℝ)*(h*L) by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf3.Propagation
