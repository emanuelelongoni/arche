import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Sixty
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.DoubleSwap
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

/-! The alternating group of degree five from one centralizer. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Involution

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


universe u

/-- grp.small-simple.a5-by-involution.proof. Both directions, including every involution in A₅. -/
theorem certificate :
    (∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] (t : G),
      orderOf t = 2 → Nat.card (C t) = 4 → Nonempty (G ≃* alternatingGroup (Fin 5))) ∧
    (∀ x : alternatingGroup (Fin 5), orderOf x = 2 → Nat.card (C x) = 4) := by
  refine ⟨?_,DoubleSwap.converse⟩
  intro G _ _ _ t ht sz
  exact Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty.indexFiveSubgroup G
    (Sixty.order ht sz)

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Involution
