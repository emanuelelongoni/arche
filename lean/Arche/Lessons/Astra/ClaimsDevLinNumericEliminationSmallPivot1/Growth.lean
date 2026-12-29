import Arche.Lessons.Next.C4Numeric.FalsePivoting

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Growth

open Arche.Lessons.Next.C4Numeric.PivotGrowth Arche.Lessons.Next.C4Numeric.FalsePivoting

/-- Write the nonzero size as m+1. The pivot for column q is row q,
and the remaining block of the last column doubles at every step. -/
theorem certificate (m : ℕ) :
    stage m 0 = W m ∧
    (∀ k ≤ m, Run (W m) k (stage m k) (left m k)) ∧
    (∀ q : Fin (m+1), ColumnPivot (stage m q) (left m q) q q) ∧
    (∀ q : Fin (m+1), q ≠ Fin.last m →
      elim (stage m q) (left m q) q q = stage m (q.val+1) ∧
      (left m q).erase q = left m (q.val+1) ∧
      ∀ i, q < i → stage m q i q / stage m q q q = -1) ∧
    (∀ k ≤ m, ∀ i, stage m k i (Fin.last m) = 2 ^ min i.val k) ∧
    (∀ k ≤ m, ∀ i j, j ≠ Fin.last m → |stage m k i j| ≤ 1) ∧
    (∀ i j, j < i → stage m m i j = 0) ∧
    (∀ i, i ≠ Fin.last m → stage m m i i = 1) ∧
    (∀ i, stage m m i (Fin.last m) = 2 ^ i.val) ∧
    stage m m (Fin.last m) (Fin.last m) = 2 ^ m := by
  refine ⟨stage_zero m,run m,?_,?_,?_,?_,(final m).1,?_,?_,(final m).2⟩
  · intro q
    by_cases h : q = Fin.last m
    · subst q
      refine ⟨by simp [left],by simp [stage],?_⟩
      intro i hi
      have eq : i = Fin.last m := by
        simp [left] at hi
        apply Fin.ext
        simp
        omega
      rw [eq]
    · exact pivot m q h
  · intro q h
    refine ⟨step_eq m q h,left_erase m q,?_⟩
    intro i hi
    simp [stage,h,hi,hi.ne']
  · intro k _ i
    simp [stage]
  · intro k _ i j hj
    simp only [stage,hj,ite_false]
    split_ifs <;> norm_num
  · intro i hi
    simp [stage,hi]
  · intro i
    simp [stage,min_eq_left (show i.val ≤ m by omega)]

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Growth
