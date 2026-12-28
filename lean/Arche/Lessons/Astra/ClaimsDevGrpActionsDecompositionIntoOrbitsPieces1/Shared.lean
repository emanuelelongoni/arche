import Arche.Drills.Items.PiecesOfActions

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Shared
open Arche.Drills.Items.PiecesOfActions MulAction

variable {G : Type*} [Group G]

lemma total (X : Type*) [MulAction G X] [Finite X] [Fintype (Orbits G X)] (g : G) :
    fixed X g = ∑ ω : Orbits G X, fixed ω.orbit g := by
  classical
  let := Fintype.ofFinite X
  rw [fixed, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := orb G) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [fixed, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨⟨x, mem_orb.mpr (Finset.mem_filter.mp x.property).2⟩,
      Subtype.ext (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2⟩
    invFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val x.property⟩,
        mem_orb.mp x.val.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Shared
