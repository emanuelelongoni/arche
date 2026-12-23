import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.UnitBall

abbrev H := lp (fun _ : ℕ => ℝ) 2

noncomputable def e (n : ℕ) : H := lp.single 2 n 1

/-- top.compact.false-bounded-closed.witness -/
theorem counterexample :
    CompleteSpace H ∧ IsClosed (closedBall (0 : H) 1) ∧
    Bornology.IsBounded (closedBall (0 : H) 1) ∧
    (∀ n, e n ∈ closedBall (0 : H) 1) ∧
    (∀ m n, m ≠ n → dist (e m) (e n) = Real.sqrt 2) ∧
    ¬ IsCompact (closedBall (0 : H) 1) := by
  have unit : ∀ n, ‖e n‖ = 1 := by
    intro n
    rw [e, lp.norm_single (by norm_num), norm_one]
  have inside : ∀ n, e n ∈ closedBall (0 : H) 1 := by
    simp [mem_closedBall, unit]
  have sep : ∀ m n, m ≠ n → dist (e m) (e n) = Real.sqrt 2 := by
    intro m n h
    have orth : inner ℝ (e m) (e n) = 0 := by
      rw [e, e, lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, orth, unit, unit]
    norm_num
  refine ⟨inferInstance, isClosed_closedBall, isBounded_closedBall, inside, sep, ?_⟩
  intro hc
  obtain ⟨_, _, φ, hm, ht⟩ := hc.tendsto_subseq inside
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (Real.sqrt 2) (by positivity)
  exact (hN N le_rfl (N+1) (by omega)).ne (sep _ _ (hm (Nat.lt_succ_self N)).ne)


end Arche.Lessons.CompactSpaces.UnitBall
