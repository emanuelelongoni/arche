import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Freyd

universe v u w
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    (G : D ⥤ C)

/-- cat.adjunction.freyd.proof, step 1: a singleton solution set. -/
theorem necessary (h : G.IsRightAdjoint) :
    PreservesLimits G ∧ SolutionSetCondition.{v} G := by
  refine ⟨inferInstance, ?_⟩
  let a := Adjunction.ofIsRightAdjoint G
  intro A
  refine ⟨PUnit, fun _ => G.leftAdjoint.obj A, fun _ => a.unit.app A, ?_⟩
  intro X f
  refine ⟨PUnit.unit, (a.homEquiv A X).symm f, ?_⟩
  rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

variable [HasLimits D]

/-- cat.adjunction.freyd.proof, step 2: lift the limiting cone and its universal map. -/
theorem pairLimits [PreservesLimits G] (A : C) :
    HasLimitsOfSize.{v,v} (StructuredArrow A G) := by
  constructor
  intro J inst
  constructor
  intro H
  let P := StructuredArrow.proj A G
  let B := H ⋙ P
  let c := limit.cone B
  let L := limit.isLimit B
  let M := isLimitOfPreserves G L
  let arrows : Cone (B ⋙ G) := {
    pt := A
    π := {
      app := fun j => (H.obj j).hom
      naturality := by
        intro i j k
        exact (Category.id_comp _).trans (StructuredArrow.w (H.map k)).symm } }
  let f := M.lift arrows
  let cone : Cone H := {
    pt := StructuredArrow.mk f
    π := {
      app := fun j => StructuredArrow.homMk (c.π.app j) (M.fac arrows j)
      naturality := by
        intro i j k
        refine (Category.id_comp _).trans ?_
        exact StructuredArrow.hom_ext _ _ (c.w k).symm } }
  let under (s : Cone H) : Cone B := P.mapCone s
  let h (s : Cone H) := L.lift (under s)
  have comm (s : Cone H) : s.pt.hom ≫ G.map (h s) = f := by
    apply M.hom_ext
    intro j
    rw [M.fac arrows j]
    change (s.pt.hom ≫ G.map (h s)) ≫ G.map (limit.π B j) = (H.obj j).hom
    rw [Category.assoc, ← G.map_comp, show h s ≫ limit.π B j = (s.π.app j).right
      from L.fac (under s) j]
    exact StructuredArrow.w _
  refine ⟨⟨⟨cone, {
    lift := fun s => StructuredArrow.homMk (h s) (comm s)
    fac := fun s j => StructuredArrow.hom_ext _ _ (L.fac (under s) j)
    uniq := ?_ }⟩⟩⟩
  intro s m hm
  apply StructuredArrow.hom_ext
  apply L.uniq (under s) m.right
  intro j
  exact congrArg (fun t => StructuredArrow.Hom.right t) (hm j)

/-- cat.adjunction.freyd.proof, step 3: reach every pair, then use initiality. -/
theorem criterion : G.IsRightAdjoint ↔ PreservesLimits G ∧ SolutionSetCondition.{v} G := by
  refine ⟨necessary G, ?_⟩
  rintro ⟨pres, cover⟩
  apply +allowSynthFailures isRightAdjointOfStructuredArrowInitials
  intro A
  have limits := pairLimits G A
  obtain ⟨ι, B, f, factor⟩ := cover A
  let S (i : ι) : StructuredArrow A G := StructuredArrow.mk (f i)
  have reach (X : StructuredArrow A G) : ∃ i, Nonempty (S i ⟶ X) := by
    obtain ⟨i, g, hg⟩ := factor _ X.hom
    exact ⟨i, ⟨StructuredArrow.homMk g hg⟩⟩
  obtain ⟨W, weak⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts reach
  exact hasInitial_of_weakly_initial_and_hasWideEqualizers weak
end Arche.Lessons.Adjunctions.Freyd
