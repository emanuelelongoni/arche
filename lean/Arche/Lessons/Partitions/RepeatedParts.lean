import Mathlib
import Arche.Lessons.Partitions.Basic

import Arche.Lessons.Partitions.OddDistinct
namespace Arche.Lessons.Partitions.RepeatedParts
noncomputable section

open OddDistinct Nat.Partition Finset

def seven : Free 3 7 := by
  let m : Roots 3 7 := ⟨1,by decide⟩
  refine ⟨fun u => if u=m then 7 else 0,?_⟩
  simp [mul_ite,m]

lemma exampleRows (u : Roots 3 7) :
    (splitRows 3 7 (by decide) seven).val u = if u.val=1 then [1,2] else [] := by
  change Nat.digits 3 (seven.val u) = _
  unfold seven
  simp only
  split
  · next h => subst u; decide
  · next h =>
      have ne : u.val ≠ 1 := fun e => h (Subtype.ext e)
      simp [ne]

/-- x.comb.partitions.repeated-parts.solution -/
theorem repeated (d n : ℕ) (hd : 2 ≤ d) :
    #(restricted n (¬ d ∣ ·)) = #(countRestricted n d) ∧
    Nonempty (Free d n ≃ Rows d n) ∧
    ∀ u : Roots 3 7, (splitRows 3 7 (by decide) seven).val u =
      if u.val=1 then [1,2] else [] := by
  have product := productCount d n (by omega)
  have bijection := splitRows d n hd
  exact ⟨product, ⟨bijection⟩, exampleRows⟩
