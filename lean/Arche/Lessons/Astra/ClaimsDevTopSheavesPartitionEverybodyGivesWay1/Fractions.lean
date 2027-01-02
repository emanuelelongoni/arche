import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Fractions

/-- The three sheets in order, indexed by 0, 1, 2. Check the given fractions,
the three weighted sums, their denominators and every directed difference. -/
theorem certificate :
    let s : Fin 3 → Fin 3 → ℚ :=
      ![![0, -1/15, -1/10], ![1/15, 0, -1/30], ![1/10, 1/30, 0]]
    let g : Fin 3 → ℚ := ![-5/6, -9/10, -14/15]
    s 0 1 + s 1 2 = s 0 2 ∧
    (∀ i, s i i = 0) ∧ (∀ i j, s j i = -s i j) ∧
    (∀ i, g i = 6*s 0 i + 10*s 1 i - 15*s 2 i) ∧
    (∀ i, (g i).den = ![6,10,15] i) ∧
    (∀ i j, s i j = g j - g i) := by
  norm_num [Fin.forall_fin_succ]

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Fractions
