import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Arche.Lessons.Monads.Split

variable {C D : Type*} [Category C] [Category D]
variable {X Y Z : C} {f g : X ⟶ Y} {h : Y ⟶ Z}

/-- cat.monads.split.proof. Mathlib puts the retracted arrow second. -/
theorem universal (d : IsSplitCoequalizer g f h) :
    f ≫ h = g ≫ h ∧ ∀ (W : C) (k : Y ⟶ W), f ≫ k = g ≫ k →
      ∃! l : Z ⟶ W, h ≫ l = k := by
  refine ⟨d.condition.symm, fun W k hk => ⟨d.rightSection ≫ k, ?_, ?_⟩⟩
  · change h ≫ d.rightSection ≫ k = k
    rw [← assoc, ← d.leftSection_top, assoc, ← hk, ← assoc,
      d.leftSection_bottom, id_comp]
  · intro l hl
    rw [← hl, ← assoc, d.rightSection_π, id_comp]

/-- cat.monads.split.proof. Apply a functor to each equation. -/
theorem preserved (d : IsSplitCoequalizer g f h) (F : C ⥤ D) :
    Nonempty (IsSplitCoequalizer (F.map g) (F.map f) (F.map h)) := by
  refine ⟨⟨F.map d.rightSection, F.map d.leftSection, ?_, ?_, ?_, ?_⟩⟩
  · rw [← F.map_comp, d.condition, F.map_comp]
  · rw [← F.map_comp, d.rightSection_π, F.map_id]
  · rw [← F.map_comp, d.leftSection_bottom, F.map_id]
  · rw [← F.map_comp, d.leftSection_top, F.map_comp]

/-- cat.monads.split.proof. Both sections are components of the unit. -/
theorem presentation {T : CategoryTheory.Monad C} (A : T.Algebra) :
    ∃ d : IsSplitCoequalizer (T.map A.a) (T.μ.app A.A) A.a,
      d.rightSection = T.η.app A.A ∧ d.leftSection = T.η.app (T.obj A.A) := by
  refine ⟨⟨_, _, A.assoc.symm, A.unit, ?_, ?_⟩, rfl, rfl⟩
  · simp
  · exact (T.η.naturality A.a).symm

/-- cat.monads.split.proof. Universal property, preservation and the algebra presentation. -/
theorem certificate (T : CategoryTheory.Monad C) :
    (∀ {P Q R : C} {u v : P ⟶ Q} {q : Q ⟶ R}, IsSplitCoequalizer v u q →
      (u ≫ q = v ≫ q ∧ ∀ (W : C) (k : Q ⟶ W), u ≫ k = v ≫ k →
        ∃! l : R ⟶ W, q ≫ l = k) ∧
      ∀ F : C ⥤ D, Nonempty (IsSplitCoequalizer (F.map v) (F.map u) (F.map q))) ∧
    ∀ A : T.Algebra, ∃ d : IsSplitCoequalizer (T.map A.a) (T.μ.app A.A) A.a,
      d.rightSection = T.η.app A.A ∧ d.leftSection = T.η.app (T.obj A.A) :=
  ⟨fun d => ⟨universal d, preserved d⟩, presentation⟩

