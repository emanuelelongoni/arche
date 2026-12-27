import Mathlib
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Gaps

def gap (f : ℕ → ℕ) := ∃ q : ℝ, 1 < q ∧ ∀ n, q * (f n : ℝ) ≤ f (n+1)

theorem certificate :
    gap (fun n => 2^n) ∧ ¬gap (fun n => (n+1)^2) ∧
    gap (fun n => (n+1).factorial) ∧ gap (fun n => Nat.fib (n+2)) := by
  refine ⟨⟨2,by norm_num,fun n => ?_⟩,?_,⟨2,by norm_num,fun n => ?_⟩,
    ⟨3/2,by norm_num,fun n => ?_⟩⟩
  · simp [pow_succ,mul_comm]
  · rintro ⟨q,hq,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (3/(q-1))
    have b := (div_lt_iff₀ (sub_pos.mpr hq)).mp hn
    specialize h n
    push_cast at h
    nlinarith [mul_lt_mul_of_pos_right b (show 0 < (n:ℝ)+1 by positivity)]
  · dsimp only
    rw [Nat.factorial_succ (n+1),Nat.cast_mul]
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · dsimp only
    rw [Nat.fib_add_two (n := n+1),Nat.fib_add_two (n := n)]
    push_cast
    linarith [show (Nat.fib n : ℝ) ≤ Nat.fib (n+1) by exact_mod_cast Nat.fib_le_fib_succ]
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Gaps
