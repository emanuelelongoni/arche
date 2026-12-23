import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.FalseFreyd

universe u
abbrev D := OrderDual Ordinal.{u}
abbrev OneObj := Discrete Unit

def G : D.{u} ⥤ OneObj := (Functor.const _).obj ⟨()⟩

/-- cat.adjunction.false-freyd.witness: each arrow type is a subsingleton. -/
theorem smallHoms : LocallySmall.{u} D.{u} := by
  constructor
  intro X Y
  infer_instance

/-- cat.adjunction.false-freyd.witness: a small supremum is a limit in reverse order. -/
theorem complete : HasLimitsOfSize.{u,u} D.{u} := by
  constructor
  intro J inst
  constructor
  intro F
  let b := fun j => OrderDual.ofDual (F.obj j)
  let c : Cone F := {
    pt := OrderDual.toDual (⨆ j, b j)
    π := { app := fun j => homOfLE (show _ ≤ F.obj j from Ordinal.le_iSup b j)
           naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  exact ⟨⟨⟨c, {
    lift := fun s => homOfLE (show s.pt ≤ c.pt from
      Ordinal.iSup_le (f := b) fun j => leOfHom (s.π.app j))
    fac := fun _ _ => Subsingleton.elim _ _
    uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩⟩

/-- cat.adjunction.false-freyd.witness: every cone in the target is limiting. -/
theorem preserves : PreservesLimitsOfSize.{u,u} G.{u} := by
  constructor
  intro J inst
  constructor
  intro F
  constructor
  intro c _
  exact ⟨{
    lift := fun s => Discrete.eqToHom (Subsingleton.elim _ _)
    fac := fun _ _ => Subsingleton.elim _ _
    uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

/-- cat.adjunction.false-freyd.witness: the putative initial ordinal misses its successor. -/
theorem noLeft : ¬ G.{u}.IsRightAdjoint := by
  rintro ⟨F, ⟨a⟩⟩
  let X := OrderDual.ofDual (F.obj ⟨()⟩)
  have f := (a.homEquiv ⟨()⟩ (OrderDual.toDual (X + 1))).symm (𝟙 _)
  have bad : X + 1 ≤ X := leOfHom f
  exact (not_le_of_gt (lt_add_one X)) bad
end Arche.Lessons.Adjunctions.FalseFreyd
