import Mathlib

namespace Arche.Lessons.Monads.Idempotent

open CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C] (T : CategoryTheory.Monad C)

theorem inverseLaw (h : IsIso T.μ) (A : T.Algebra) :
    A.a ≫ T.η.app A.A = 𝟙 _ := by
  have e : T.η.app (T.obj A.A) = T.map (T.η.app A.A) := by
    apply (cancel_mono (T.μ.app A.A)).mp
    erw [T.left_unit, T.right_unit]; rfl
  erw [T.unit_naturality, e, ← T.map_comp, A.unit, T.map_id]; rfl

theorem full (h : ∀ A : T.Algebra, IsIso A.a) : T.forget.Full := by
  constructor
  intro A B f
  change A.A ⟶ B.A at f
  refine ⟨⟨f, ?_⟩, rfl⟩
  have := h A
  have e : A.a ≫ T.η.app A.A = 𝟙 _ := by
    apply (cancel_mono A.a).mp
    erw [Category.assoc, A.unit, Category.comp_id, Category.id_comp]
  erw [← Category.id_comp (T.map f), ← e, Category.assoc, Category.assoc, ← T.unit_naturality_assoc,
    B.unit, Category.comp_id]

theorem invertible (h : T.forget.Full) : IsIso T.μ := by
  suffices ∀ X, IsIso (T.μ.app X) from NatIso.isIso_of_isIso_app T.μ
  intro X
  let A := T.free.obj X
  let B := T.free.obj (T.obj X)
  obtain ⟨g, hg⟩ := h.map_surjective
    (show T.forget.obj A ⟶ T.forget.obj B from T.η.app (T.obj X))
  change g.f = T.η.app (T.obj X) at hg
  have k : T.map g.f ≫ T.μ.app (T.obj X) = T.μ.app X ≫ g.f := g.h
  erw [hg, T.right_unit] at k
  exact ⟨T.η.app (T.obj X), k.symm, T.left_unit X⟩

def HasStructure (X : C) : Prop :=
  ∃ a : T.obj X ⟶ X, T.η.app X ≫ a = 𝟙 X ∧ T.μ.app X ≫ a = T.map a ≫ a

theorem fixed (h : IsIso T.μ) (X : C) : HasStructure T X ↔ IsIso (T.η.app X) := by
  constructor
  · rintro ⟨a,u,m⟩
    exact ⟨a,u,inverseLaw T h ⟨X,a,u,m⟩⟩
  · intro i
    have e : T.map (inv (T.η.app X)) = T.μ.app X := by
      apply (cancel_epi (T.map (T.η.app X))).mp
      erw [← T.map_comp, IsIso.hom_inv_id, T.map_id, T.right_unit]
    exact ⟨_, IsIso.hom_inv_id _, by erw [e]⟩

/-- cat.monads.idempotent.proof. The cycle and reflection expressed by its universal arrows. -/
theorem reflection :
    List.TFAE [IsIso T.μ, ∀ A : T.Algebra, IsIso A.a, T.forget.Full] ∧
    (IsIso T.μ → (∀ A : T.Algebra, A.a ≫ T.η.app A.A = 𝟙 _) ∧
      (∀ X, HasStructure T X ↔ IsIso (T.η.app X)) ∧
      ∀ X, IsIso (T.η.app (T.obj X)) ∧
        ∀ Y, IsIso (T.η.app Y) → ∀ f : X ⟶ Y, ∃! g : T.obj X ⟶ Y, T.η.app X ≫ g = f) := by
  constructor
  · tfae_have 1 → 2 := fun h A => ⟨T.η.app A.A, inverseLaw T h A, A.unit⟩
    tfae_have 2 → 3 := full T
    tfae_have 3 → 1 := invertible T
    tfae_finish
  intro h
  refine ⟨inverseLaw T h, fixed T h, fun X => ⟨?_, ?_⟩⟩
  · exact (fixed T h _).mp ⟨_, T.left_unit X, (T.assoc X).symm⟩
  intro Y i f
  refine ⟨T.map f ≫ inv (T.η.app Y), ?_, ?_⟩
  · dsimp only
    erw [← Category.assoc, ← T.unit_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  intro g hg
  have e : T.η.app (T.obj X) = T.map (T.η.app X) := by
    apply (cancel_mono (T.μ.app X)).mp
    erw [T.left_unit, T.right_unit]; rfl
  apply (cancel_mono (T.η.app Y)).mp
  erw [T.unit_naturality, e, ← T.map_comp, hg, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

end Arche.Lessons.Monads.Idempotent
