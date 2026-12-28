import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinRankProductsFallingRanks1.Rank
open Matrix

/-- Positive definiteness and absolute homogeneity alone already rule it out. -/
theorem certificate {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ ∃ N : Matrix (Fin m) (Fin n) ℝ → ℝ,
      (∀ A, A ≠ 0 → 0 < N A) ∧
      (∀ (r : ℝ) A, N (r • A) = |r| * N A) ∧
      (∀ A B, N (A-B) = ((A-B).rank : ℝ)) := by
  rintro ⟨N,pos,hom,dist⟩
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun _ _ => 1)
  have nz : A ≠ 0 := by
    intro h
    have := congrArg (fun B : Matrix (Fin m) (Fin n) ℝ => B ⟨0,hm⟩ ⟨0,hn⟩) h
    exact one_ne_zero (α := ℝ) this
  have val (B) : N B = (B.rank : ℝ) := by simpa using dist B 0
  have eq : (2:ℝ) * N A = N A := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← hom,val,val,
      rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
  linarith [pos A nz]
end Arche.Lessons.Astra.ClaimsDevLinRankProductsFallingRanks1.Rank
