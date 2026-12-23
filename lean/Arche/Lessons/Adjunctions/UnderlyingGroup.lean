import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.UnderlyingGroup

universe u

/-- x.cat.adjunction.underlying-group.solution: preservation of the empty colimit
would make the singleton initial, contradicting the two constant maps. -/
theorem noRight : ¬ (forget GrpCat.{u}).IsLeftAdjoint := by
  intro h
  let U := forget GrpCat.{u}
  have preserves : PreservesColimits U := by unfold U; infer_instance
  let E := GrpCat.of PUnit.{u+1}
  let unique (X : GrpCat.{u}) : Unique (E ⟶ X) := by
    refine ⟨⟨GrpCat.ofHom (1 : PUnit.{u+1} →* X)⟩, fun f => ?_⟩
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    have hx : x = (1 : E) := Subsingleton.elim _ _
    rw [hx, map_one, map_one]
  have init : IsInitial E := IsInitial.ofUnique E
  have singleton := IsInitial.isInitialObj U E init
  let a : U.obj E ⟶ ULift.{u} Bool := ↾fun _ => ⟨false⟩
  let b : U.obj E ⟶ ULift.{u} Bool := ↾fun _ => ⟨true⟩
  have eq := singleton.hom_ext a b
  have bad : false = true := congrArg (fun f : U.obj E ⟶ ULift.{u} Bool => (f PUnit.unit).down) eq
  contradiction
end Arche.Lessons.Adjunctions.UnderlyingGroup
