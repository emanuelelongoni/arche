import Arche.Lessons.CoveringDimension.Subspace

/-!
# The dimension of a union of two sets

Certifies `top.dimension.false-union.witness`. The condition `dim X ≤ n` is `CovLE X (n + 1)`.
-/

namespace Arche.Lessons.CoveringDimension.FalseUnion
open Set Basic

/-- The claim, for a fixed `n`: `dim Y ≤ n` and `dim Z ≤ n` imply `dim (Y ∪ Z) ≤ n`. -/
def Claim (n : ℕ) : Prop :=
  ∀ (X : Type) [MetricSpace X] (Y Z : Set X), Y ∪ Z = univ →
    CovLE Y (n + 1) → CovLE Z (n + 1) → CovLE X (n + 1)

/-- The set of the rational numbers in the line. -/
abbrev Q : Set ℝ := range ((↑) : ℚ → ℝ)

/-- Intervals with irrational end points are clopen in the rational numbers. -/
theorem rational : CovLE Q (0 + 1) :=
  Zero.covLE_of_base (Zero.base_of_dense_compl dense_irrational)

/-- Intervals with rational end points are clopen in the irrational numbers. -/
theorem irrational : CovLE (Qᶜ : Set ℝ) (0 + 1) :=
  Zero.covLE_of_base (Zero.base_of_dense_compl (by rw [compl_compl]; exact Rat.denseRange_cast))

/-- The line has no base of clopen sets, because it is connected. -/
theorem line : ¬ CovLE ℝ (0 + 1) := by
  intro h
  obtain ⟨C, hC, h0, hs⟩ := Zero.base_of_separated (Zero.separated_of_covLE h) 0 (Iio 1)
    isOpen_Iio (by simp)
  rcases isClopen_iff.1 hC with rfl | rfl
  · exact h0
  · exact absurd (hs (mem_univ (1 : ℝ))) (by simp)

/-- `top.dimension.false-union.witness`. The claim is false for `n = 0`: the line is the union
of the rational and the irrational numbers. What remains true, for `n ≥ -1` with `m = n + 1`:
the claim holds for closed `Y` and `Z`, and in general `dim X ≤ 2n + 1`, that is
`CovLE X (2n + 2)` with `2n + 2 = m + m`. -/
theorem falseUnion :
    (Q ∪ (Qᶜ : Set ℝ) = univ ∧ CovLE Q (0 + 1) ∧
      CovLE (Qᶜ : Set ℝ) (0 + 1) ∧ ¬ CovLE ℝ (0 + 1)) ∧
    ¬ Claim 0 ∧
    (∀ (X : Type*) [MetricSpace X] (Y Z : Set X) (m : ℕ), Y ∪ Z = univ → CovLE Y m → CovLE Z m →
      (IsClosed Y → IsClosed Z → CovLE X m) ∧ CovLE X (m + m)) := by
  refine ⟨⟨union_compl_self _, rational, irrational, line⟩,
    fun h => line (h ℝ _ _ (union_compl_self _) rational irrational),
    fun X _ Y Z m hu hY hZ => ⟨fun cY cZ => ?_, Subspace.union hu hY hZ⟩⟩
  refine SumTheorem.countable_sum' (A := fun b : Bool => cond b Y Z) (fun b => ?_) ?_ fun b => ?_
  · cases b; exacts [cZ, cY]
  · rw [← hu, union_eq_iUnion]
  · cases b; exacts [hZ, hY]

end Arche.Lessons.CoveringDimension.FalseUnion
