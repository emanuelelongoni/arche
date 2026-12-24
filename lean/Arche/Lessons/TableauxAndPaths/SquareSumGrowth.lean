import Mathlib
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.TableauxAndPaths.SquareSumGrowth
open Arche.Lessons.TableauxAndPaths.Tableaux YoungDiagram Finset
variable {n : ℕ}

/-- comb.tableaux.square-sum.proof-by-growth. Group pairs by their common shape. -/
theorem squareSum (n : ℕ) : ∑ a : Shape n, f a ^ 2 = n.factorial := by
  have byShape : Fintype.card (Pairs n) = ∑ a : Shape n, f a ^ 2 := by
    unfold Pairs
    rw [Fintype.card_sigma]
    simp [Fintype.card_prod,f,pow_two]
  have count := Fintype.card_congr (correspondence n)
  rw [← byShape,← count,Fintype.card_perm,Fintype.card_fin]

end Arche.Lessons.TableauxAndPaths.SquareSumGrowth
