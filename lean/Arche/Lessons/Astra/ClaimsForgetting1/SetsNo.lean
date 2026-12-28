import Mathlib
namespace Arche.Lessons.Astra.ClaimsForgetting1.SetsNo
open CategoryTheory Opposite

universe u

/-- Under a putative equivalence, the empty set becomes an inhabited set A.
Yet the reverse hom-set bijection makes all maps out of A unique when they exist. -/
theorem certificate : ¬ Nonempty (Type u ≌ (Type u)ᵒᵖ) := by
  rintro ⟨E⟩
  let Z := ULift.{u} Bool
  let A := unop (E.functor.obj PEmpty)
  let into := (E.toAdjunction.homEquiv PEmpty (op Z)).symm (↾PEmpty.elim)
  let a : A := into.unop (ULift.up false)
  let f : A ⟶ Z := ↾fun _ => ULift.up false
  let g : A ⟶ Z := ↾fun _ => ULift.up true
  let e := E.symm.toAdjunction.homEquiv (op Z) PEmpty
  have eq : f = g := by
    apply Quiver.Hom.op_inj
    apply e.symm.injective
    ext x
    exact PEmpty.elim (e.symm f.op x)
  have impossible : false = true := congrArg (fun h : A ⟶ Z => (h a).down) eq
  contradiction

end Arche.Lessons.Astra.ClaimsForgetting1.SetsNo
