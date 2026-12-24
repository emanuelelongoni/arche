import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Arche.Lessons.Monads.Extremes

open Kleisli.Adjunction
variable {C D : Type*} [Category C] [Category D]
variable (T : CategoryTheory.Monad C)

def first : toKleisli T ⊣ fromKleisli T :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => { toFun := fun f => f.of, invFun := fun g => ⟨g⟩ }
    homEquiv_naturality_left_symm := by
      intro X Y Z f g
      apply Kleisli.hom_ext
      simp [← T.η.naturality_assoc g] }

/-- cat.monads.extremes.proof. Identify the induced data componentwise. -/
theorem induced :
    (∀ X, (first T).unit.app X = T.η.app X) ∧
    (∀ X, ((first T).counit.app X).of = 𝟙 (T.obj X.of)) ∧
    (∀ X Y (f : X ⟶ Y), (first T).toMonad.map f = T.map f) ∧
    (∀ X, (first T).toMonad.μ.app X = T.μ.app X) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro X Y f
    change T.map (f ≫ T.η.app Y) ≫ T.μ.app Y = _
    simp
  · intro X
    change T.map (𝟙 (T.obj X)) ≫ T.μ.app X = _
    simp

variable {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)

def liftFree : Kleisli a.toMonad ⥤ D where
  obj X := F.obj X.of
  map g := (a.homEquiv _ _).symm g.of
  map_id X := a.left_triangle_components X.of
  map_comp {X Y Z} g h := by
    apply (a.homEquiv X.of (F.obj Z.of)).injective
    rw [Equiv.apply_symm_apply, a.homEquiv_naturality_right, Equiv.apply_symm_apply,
      a.homEquiv_counit, G.map_comp]
    rfl

/-- cat.monads.extremes.proof. The transpose determines the full and faithful lift. -/
theorem initial :
    (toKleisli a.toMonad ⋙ liftFree a = F) ∧
    (liftFree a ⋙ G = fromKleisli a.toMonad) ∧
    (∀ X Y, Function.Bijective ((liftFree a).map (X := X) (Y := Y))) ∧
    ∀ L : Kleisli a.toMonad ⥤ D, toKleisli a.toMonad ⋙ L = F →
      (∀ X Y (g : X ⟶ Y), HEq (L.map g) (F.map g.of ≫ a.counit.app (F.obj Y.of))) →
      L = liftFree a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Functor.hext (fun _ => rfl) ?_
    intro X Y f
    apply heq_of_eq
    change F.map (f ≫ a.unit.app Y) ≫ a.counit.app _ = _
    rw [F.map_comp, assoc, a.left_triangle_components, comp_id]
  · refine Functor.hext (fun _ => rfl) ?_
    intro X Y g
    apply heq_of_eq
    exact G.map_comp _ _
  · intro X Y
    let e : (X ⟶ Y) ≃ (X.of ⟶ G.obj (F.obj Y.of)) :=
      { toFun := fun g => g.of, invFun := fun g => ⟨g⟩ }
    exact (e.trans (a.homEquiv _ _).symm).bijective
  · intro L hl hm
    exact Functor.hext (fun X => congrArg (fun H : C ⥤ D => H.obj X.of) hl) hm

/-- cat.monads.extremes.proof. With underlying functor fixed, the only
remaining data of a comparison are the actions on its objects. -/
theorem terminal :
    CategoryTheory.Monad.comparison a ⋙ a.toMonad.forget = G ∧
    F ⋙ CategoryTheory.Monad.comparison a = a.toMonad.free ∧
    ∀ k : ∀ B, a.toMonad.obj (G.obj B) ⟶ G.obj B,
      (∀ X, k (F.obj X) = a.toMonad.μ.app X) →
      (∀ B B' (h : B ⟶ B'), a.toMonad.map (G.map h) ≫ k B' = k B ≫ G.map h) →
      ∀ B, k B = G.map (a.counit.app B) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k free nat B
  have e := nat (F.obj (G.obj B)) B (a.counit.app B)
  rw [free] at e
  have h := congrArg (fun u => a.toMonad.map (a.toMonad.η.app (G.obj B)) ≫ u) e
  rw [← assoc, ← Functor.map_comp, show a.toMonad.η.app (G.obj B) ≫ G.map (a.counit.app B) = 𝟙 _ from a.right_triangle_components B, a.toMonad.map_id,
    id_comp, ← assoc] at h
  exact h.trans ((congrArg (fun u : a.toMonad.obj (G.obj B) ⟶ a.toMonad.obj (G.obj B) =>
    u ≫ G.map (a.counit.app B)) (a.toMonad.right_unit (G.obj B))).trans (id_comp _))

lemma sameTarget {T : CategoryTheory.Monad C} {P P' Q Q' : T.Algebra}
    (i : P ⟶ Q) (j : P' ⟶ Q') (hP : P = P') (hQ : Q.A = Q'.A)
    (h : HEq i.f j.f) (s : Q'.A ⟶ P'.A) (hs : s ≫ j.f = 𝟙 _) : Q = Q' := by
  subst P'
  cases Q
  cases Q'
  cases hQ
  have he := eq_of_heq h
  have e := i.h
  rw [he, ← j.h] at e
  have cancel := congrArg (fun u => T.map s ≫ u) e
  simp only [← Functor.map_comp_assoc, hs, T.map_id, id_comp] at cancel
  congr

lemma sameArrow {T : CategoryTheory.Monad C} {P P' Q Q' : T.Algebra}
    (i : P ⟶ Q) (j : P' ⟶ Q') (hP : P = P') (hQ : Q = Q')
    (h : HEq i.f j.f) : HEq i j := by
  subst P' Q'
  exact heq_of_eq (CategoryTheory.Monad.Algebra.Hom.ext (eq_of_heq h))

lemma underlying {H H' : D ⥤ C} (h : H = H') {P Q : D} (f : P ⟶ Q) :
    HEq (H.map f) (H'.map f) := by subst H'; rfl

lemma strict : ∃! K : D ⥤ a.toMonad.Algebra,
    K ⋙ a.toMonad.forget = G ∧ F ⋙ K = a.toMonad.free := by
  refine ⟨CategoryTheory.Monad.comparison a, ⟨rfl,rfl⟩, ?_⟩
  rintro K ⟨hg,hf⟩
  have obj (B : D) : K.obj B = (CategoryTheory.Monad.comparison a).obj B :=
    sameTarget (K.map (a.counit.app B)) ((CategoryTheory.Monad.comparison a).map (a.counit.app B))
      (congrArg (fun H : C ⥤ a.toMonad.Algebra => H.obj (G.obj B)) hf)
      (congrArg (fun H : D ⥤ C => H.obj B) hg)
      (underlying hg _) (a.unit.app _) (a.right_triangle_components B)
  exact Functor.hext obj fun P Q f => sameArrow _ _ (obj P) (obj Q) (underlying hg f)

/-- cat.monads.extremes.proof. Kleisli data, the full and faithful lift,
and strict uniqueness of the comparison into algebras. -/
theorem certificate :
    ((∀ X, (first T).unit.app X = T.η.app X) ∧
    (∀ X, ((first T).counit.app X).of = 𝟙 (T.obj X.of)) ∧
    (∀ X Y (f : X ⟶ Y), (first T).toMonad.map f = T.map f) ∧
    (∀ X, (first T).toMonad.μ.app X = T.μ.app X)) ∧
    ((toKleisli a.toMonad ⋙ liftFree a = F) ∧
    (liftFree a ⋙ G = fromKleisli a.toMonad) ∧
    (∀ X Y, Function.Bijective ((liftFree a).map (X := X) (Y := Y))) ∧
    ∀ L : Kleisli a.toMonad ⥤ D, toKleisli a.toMonad ⋙ L = F →
      (∀ X Y (g : X ⟶ Y), HEq (L.map g) (F.map g.of ≫ a.counit.app (F.obj Y.of))) →
      L = liftFree a) ∧
    ∃! K : D ⥤ a.toMonad.Algebra,
      K ⋙ a.toMonad.forget = G ∧ F ⋙ K = a.toMonad.free :=
  ⟨induced T, initial a, strict a⟩

