import Arche.Lessons.Rank.Minors

set_option autoImplicit false

namespace Arche.Developments.RootInTheAnswer.Claim4

open Matrix

/-!
Certificate for the claim `m4` of `dev.lin.rank.minors.root-in-the-answer`, stated in the section
"Rank as a shape": a small enough change of a real matrix does not make its rank smaller.
-/

/-- The claim `m4`. The proof is that of the page: a square part of size `rank A` with a
determinant other than 0 keeps such a determinant when the entries change little. -/
theorem certificate (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : Matrix (Fin m) (Fin n) ℝ,
      (∀ i j, |B i j - A i j| < ε) → A.rank ≤ B.rank := by
  obtain ⟨r, c, h⟩ := (Arche.Lessons.Rank.Minors.minors A A.rank).2 le_rfl
  -- the determinant of the part is a continuous function of the entries
  let f : (Fin m → Fin n → ℝ) → ℝ := fun B => ((Matrix.of B).submatrix r c).det
  have hf : Continuous f := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (continuous_apply (c j)).comp (continuous_apply (r i))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_ne.preimage hf) (fun i j => A i j) h
  refine ⟨ε, hε, fun B hB => (Arche.Lessons.Rank.Minors.minors B A.rank).1 ⟨r, c, ?_⟩⟩
  refine hball (a := fun i j => B i j) ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq]
  exact hB i j

end Arche.Developments.RootInTheAnswer.Claim4
