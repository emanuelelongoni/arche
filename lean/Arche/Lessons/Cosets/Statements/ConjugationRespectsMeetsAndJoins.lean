import Mathlib

namespace Arche.Lessons.Cosets.Statements.ConjugationRespectsMeetsAndJoins

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.conjugation-respects-meets-and-joins. -/
theorem conjugationRespectsMeetsAndJoins {ι : Type*} [Nonempty ι]
    (g : G) (S : Set G) (H : ι → Subgroup G) (K L : Subgroup G) :
    let c := (MulAut.conj g).toMonoidHom
    (closure S).map c = closure ((fun x => g * x * g⁻¹) '' S) ∧
    (⨅ i, H i).map c = (⨅ i, (H i).map c) ∧
    (closure (⋃ i, (H i : Set G))).map c = closure (⋃ i, ((H i).map c : Set G)) ∧
    (K ⊓ L).map c = K.map c ⊓ L.map c ∧
    (K ⊔ L).map c = K.map c ⊔ L.map c := by
  dsimp only
  let c := (MulAut.conj g).toMonoidHom
  have inj : Function.Injective c := (MulAut.conj g).injective
  refine ⟨MonoidHom.map_closure c S, map_iInf c inj H, ?_, map_inf K L c inj, map_sup K L c⟩
  simpa only [Subgroup.closure_iUnion, closure_eq] using map_iSup c H

end Arche.Lessons.Cosets.Statements.ConjugationRespectsMeetsAndJoins
