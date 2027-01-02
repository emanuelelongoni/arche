import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple
open scoped MatrixGroups
open Arche.Lessons.Astra.LinearPslSimple1
open Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

theorem five : Nonempty (PSL(2,ZMod 5) ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨card,inst⟩ := Orders.tabulated (F := ZMod 5) (n := 2) (m := 60)
    (by rw [Nat.card_zmod]; decide)
  exact indexFiveSubgroup _ card

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple
