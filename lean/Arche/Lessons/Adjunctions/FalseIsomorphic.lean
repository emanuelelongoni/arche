import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.FalseIsomorphic
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

structure Indiscrete (α : Type) where
  val : α
instance {α : Type} [Subsingleton α] : Subsingleton (Indiscrete α) :=
  ⟨by rintro ⟨a⟩ ⟨b⟩; rw [Subsingleton.elim a b]⟩

instance {α : Type} : Category (Indiscrete α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

abbrev I := Indiscrete Bool
abbrev OneObj := Indiscrete Unit

def collapse : I ⥤ OneObj := (Functor.const I).obj ⟨()⟩

/-- cat.adjunction.false-isomorphic.witness -/
theorem witness :
    (∀ a b : I, Nonempty (a ≅ b)) ∧ collapse.IsEquivalence ∧
    (∀ H : I ⥤ OneObj, ¬ Function.Bijective H.obj) ∧
    (∀ H : OneObj ⥤ I, ¬ Function.Bijective H.obj) := by
  have arrows (a b : I) : Nonempty (a ≅ b) :=
    ⟨⟨(), (), Subsingleton.elim (α := Unit) _ _, Subsingleton.elim (α := Unit) _ _⟩⟩
  let : collapse.Full := ⟨fun _ => ⟨(), Subsingleton.elim (α := Unit) _ _⟩⟩
  let : collapse.Faithful := ⟨fun h => Subsingleton.elim (α := Unit) _ _⟩
  let : collapse.EssSurj := ⟨fun b => ⟨⟨false⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  have ne : (⟨false⟩ : I) ≠ ⟨true⟩ := by intro h; cases h
  refine ⟨arrows, {}, fun H h => ne (h.1 (Subsingleton.elim _ _)), ?_⟩
  intro H h
  obtain ⟨x,hx⟩ := h.2 ⟨false⟩
  obtain ⟨y,hy⟩ := h.2 ⟨true⟩
  exact ne (hx.symm.trans ((congrArg H.obj (Subsingleton.elim x y)).trans hy))

end Arche.Lessons.Adjunctions.FalseIsomorphic
