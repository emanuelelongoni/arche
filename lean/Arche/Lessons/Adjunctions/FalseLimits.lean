import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.FalseLimits
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

open AddCommGrpCat

def extend : AddCommGrpCat.free.{0} ⊣ forget AddCommGrpCat.{0} :=
  Adjunction.mkOfHomEquiv
    { homEquiv S B := ConcreteCategory.homEquiv.trans
        (FreeAddCommGroup.lift.symm.trans TypeCat.homEquiv.symm)
      homEquiv_naturality_left_symm := by
        intro X Y B f g
        ext x
        change FreeAddCommGroup.lift (fun t => g (f t)) x =
          FreeAddCommGroup.lift (fun t => g t) (FreeAddCommGroup.map (fun t => f t) x)
        exact FreeAddCommGroup.lift_comp (fun t => f t) (fun t => g t) x
      homEquiv_naturality_right := by intros; ext; rfl }

abbrev L := AddCommGrpCat.free.{0}

def rankOne : (L.obj (Unit × Unit) : Type) ≃+ ℤ :=
  by
    letI : Unique (Unit × Unit) := ⟨inferInstance, fun _ => Subsingleton.elim _ _⟩
    exact FreeAddCommGroup.uniqueEquiv _

def rankTwo : (FreeAddCommGroup Unit × FreeAddCommGroup Unit) ≃+ ℤ × ℤ :=
  (FreeAddCommGroup.uniqueEquiv Unit).prodCongr (FreeAddCommGroup.uniqueEquiv Unit)

lemma distinct : ¬ Nonempty (L.obj (Unit × Unit) ≅
    AddCommGrpCat.of (FreeAddCommGroup Unit × FreeAddCommGroup Unit)) := by
  rintro ⟨i⟩
  let e : ℤ ≃+ ℤ × ℤ := rankOne.symm.trans ((i.addCommGroupIsoToAddEquiv).trans rankTwo)
  have h := e.toIntLinearEquiv.finrank_eq
  simp [Module.finrank_prod] at h

/-- cat.adjunction.false-limits.witness -/
theorem witness :
    Nonempty (L ⊣ forget AddCommGrpCat.{0}) ∧
    ¬ PreservesLimit (pair Unit Unit) L ∧ PreservesColimitsOfSize.{0,0} L := by
  refine ⟨⟨extend⟩, ?_, inferInstance⟩
  intro h
  let p := binaryProductLimitCone (L.obj Unit) (L.obj Unit)
  let i := L.mapIso (Types.binaryProductIso Unit Unit).symm ≪≫
    PreservesLimitPair.iso L Unit Unit ≪≫ limit.isoLimitCone p
  exact distinct ⟨i⟩

/-- cat.adjunction.false-limits.witness, the coproduct contrast. -/
theorem disjointUnion (X Y : Type) :
    Nonempty (L.obj (X ⊕ Y) ≅ L.obj X ⨿ L.obj Y) :=
  ⟨L.mapIso (Types.binaryCoproductIso X Y).symm ≪≫ (PreservesColimitPair.iso L X Y).symm⟩

end Arche.Lessons.Adjunctions.FalseLimits
