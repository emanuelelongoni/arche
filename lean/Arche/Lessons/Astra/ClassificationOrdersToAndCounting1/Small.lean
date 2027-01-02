import Arche.Lessons.Astra.ClassificationListUpTo1.Assembly
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Rows

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Small
open Shared ClassificationListUpTo1.Shared
open ClassificationListUpTo1.Assembly (certificate distinct)

theorem row (k : Fin 15) : gnu (k.val+1) = ClassificationListUpTo1.Assembly.gnu k := by
  let I := {i // Nat.card (M i) = k.val+1}
  let L : I → Model (k.val+1) := fun i =>
    ⟨M i.val, inferInstance, Nat.finite_of_card_ne_zero (i.property.symm ▸ Nat.succ_ne_zero k.val),
      i.property⟩
  refine (Rows.transfer L ?_ ?_).trans (certificate.{0}.2.2.2.1 k)
  · intro A
    obtain ⟨i,⟨e⟩,_⟩ := certificate.2.1 A.carrier (by rw [A.size]; omega)
    exact ⟨⟨i, (Nat.card_congr e.toEquiv).symm.trans A.size⟩, ⟨e⟩⟩
  · rintro i j ⟨e⟩
    exact Subtype.ext (distinct (i := i.val) (j := j.val) e)

theorem counts : gnu 8 = 5 ∧ gnu 12 = 5 ∧ ∑ i : Fin 15, gnu (i.val+1) = 28 := by
  refine ⟨row 7, row 11, ?_⟩
  simp_rw [row]
  exact certificate.{0}.2.2.2.2.1

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Small
