import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Arche.Lessons.Monads.Limits

variable {C J : Type*} [Category C] [Category J] {T : CategoryTheory.Monad C}
  (D : J ⥤ T.Algebra) (c : Cone (D ⋙ T.forget)) (p : IsLimit c)

def family : Cone (D ⋙ T.forget) where
  pt := T.obj c.pt
  π := {
    app := fun j => T.map (c.π.app j) ≫ (D.obj j).a
    naturality := by
      intro i j f
      dsimp
      rw [id_comp, assoc, ← (D.map f).h, ← Functor.map_comp_assoc]
      exact congrArg (fun u => T.map u ≫ (D.obj j).a) (c.w f).symm }

include p in
/-- cat.monads.limits.proof. The projections determine the action uniquely. -/
theorem uniqueAction : ∃! a : T.obj c.pt ⟶ c.pt,
    ∀ j, a ≫ c.π.app j = T.map (c.π.app j) ≫ (D.obj j).a :=
  ⟨p.lift (family D c), p.fac _, fun m h => p.uniq (family D c) m h⟩

def apex : T.Algebra where
  A := c.pt
  a := p.lift (family D c)
  unit := by
    apply p.hom_ext
    intro j
    rw [assoc, p.fac]
    dsimp [family]
    rw [← T.η.naturality_assoc, (D.obj j).unit]
    simp
  assoc := by
    apply p.hom_ext
    intro j
    rw [assoc, assoc, p.fac]
    dsimp [family]
    rw [← Functor.map_comp_assoc, p.fac]
    dsimp [family]
    rw [← T.μ.naturality_assoc, (D.obj j).assoc, Functor.map_comp, assoc]
    rfl

def lifted : Cone D where
  pt := apex D c p
  π := {
    app := fun j => { f := c.π.app j, h := (p.fac (family D c) j).symm }
    naturality := by
      intro i j f
      ext1
      simpa using (c.w f).symm }

/-- cat.monads.limits.proof. The underlying mediator respects the action
by comparison on each projection. -/
theorem limiting : Nonempty (IsLimit (lifted D c p)) := by
  let base := fun s : Cone D => T.forget.mapCone s
  let med : ∀ s : Cone D, s.pt ⟶ (lifted D c p).pt := fun s =>
    { f := p.lift (base s)
      h := by
        apply p.hom_ext
        intro j
        dsimp [lifted, apex]
        rw [assoc, assoc, p.fac (family D c), p.fac (base s)]
        dsimp [family]
        rw [← Functor.map_comp_assoc, p.fac]
        exact (s.π.app j).h }
  refine ⟨⟨med, ?_, ?_⟩⟩
  · intro s j
    ext1
    exact p.fac (base s) j
  · intro s m hm
    ext1
    apply p.uniq (base s)
    intro j
    exact congrArg (fun u => u.f) (hm j)

/-- cat.monads.limits.proof. The unique compatible map is precisely
the action on the vertex of the limiting cone. -/
theorem certificate :
    (∀ m : T.obj c.pt ⟶ c.pt,
      (∀ j, m ≫ c.π.app j = T.map (c.π.app j) ≫ (D.obj j).a) ↔
      m = (lifted D c p).pt.a) ∧ Nonempty (IsLimit (lifted D c p)) := by
  refine ⟨fun m => ⟨fun h => p.uniq (family D c) m h, ?_⟩, limiting D c p⟩
  rintro rfl j
  exact p.fac (family D c) j

