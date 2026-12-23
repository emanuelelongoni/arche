import Mathlib

namespace Arche.Lessons.Monads.Distributive

open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] {S T : CategoryTheory.Monad C}

structure Law (S T : CategoryTheory.Monad C) where
  l : T.toFunctor ⋙ S.toFunctor ⟶ S.toFunctor ⋙ T.toFunctor
  u (X : C) : S.map (T.η.app X) ≫ l.app X = T.η.app (S.obj X)
  m (X : C) : S.map (T.μ.app X) ≫ l.app X =
    l.app (T.obj X) ≫ T.map (l.app X) ≫ T.μ.app (S.obj X)
  e (X : C) : S.η.app (T.obj X) ≫ l.app X = T.map (S.η.app X)
  p (X : C) : S.μ.app (T.obj X) ≫ l.app X =
    S.map (l.app X) ≫ l.app (S.obj X) ≫ T.map (S.μ.app X)

variable (d : Law S T)

@[reassoc]
lemma natural {X Y : C} (f : X ⟶ Y) :
    S.map (T.map f) ≫ d.l.app Y = d.l.app X ≫ T.map (S.map f) :=
  d.l.naturality f

def liftedObj (A : S.Algebra) : S.Algebra where
  A := T.obj A.A
  a := d.l.app A.A ≫ T.map A.a
  unit := by
    erw [← Category.assoc, d.e, ← T.map_comp, A.unit, T.map_id]; rfl
  assoc := by
    erw [← Category.assoc, d.p, Category.assoc, Category.assoc, ← T.map_comp,
      A.assoc, T.map_comp, S.map_comp, Category.assoc, natural_assoc]

def lifted : S.Algebra ⥤ S.Algebra where
  obj := liftedObj d
  map {A B} f := {
    f := T.map f.f
    h := by
      change S.map (T.map f.f) ≫ d.l.app _ ≫ T.map B.a =
        (d.l.app _ ≫ T.map A.a) ≫ T.map f.f
      erw [natural_assoc, ← T.map_comp, f.h, T.map_comp, Category.assoc] }
  map_id A := CategoryTheory.Monad.Algebra.Hom.ext (T.map_id A.A)
  map_comp f g := CategoryTheory.Monad.Algebra.Hom.ext (T.map_comp f.f g.f)

def liftMonad : CategoryTheory.Monad S.Algebra where
  toFunctor := lifted d
  η := {
    app := fun A => {
      f := T.η.app A.A
      h := by
        change S.map (T.η.app A.A) ≫ d.l.app _ ≫ T.map A.a = A.a ≫ T.η.app _
        erw [← Category.assoc, d.u, ← T.unit_naturality] }
    naturality := fun _ _ f => CategoryTheory.Monad.Algebra.Hom.ext (T.η.naturality f.f) }
  μ := {
    app := fun A => {
      f := T.μ.app A.A
      h := by
        change S.map (T.μ.app A.A) ≫ d.l.app _ ≫ T.map A.a =
          (d.l.app (T.obj A.A) ≫ T.map (d.l.app _ ≫ T.map A.a)) ≫ T.μ.app _
        erw [← Category.assoc, d.m, T.map_comp, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, T.mu_naturality] }
    naturality := fun _ _ f => CategoryTheory.Monad.Algebra.Hom.ext (T.μ.naturality f.f) }
  assoc A := CategoryTheory.Monad.Algebra.Hom.ext (T.assoc A.A)
  left_unit A := CategoryTheory.Monad.Algebra.Hom.ext (T.left_unit A.A)
  right_unit A := CategoryTheory.Monad.Algebra.Hom.ext (T.right_unit A.A)

def composite := (S.adj.comp (liftMonad d).adj).toMonad

/-- cat.monads.distributive.proof, steps 1 and 2. Read the composite adjunction. -/
theorem formulas (X : C) :
    (composite d).obj X = T.obj (S.obj X) ∧
    (composite d).η.app X = S.η.app X ≫ T.η.app (S.obj X) ∧
    (composite d).μ.app X = T.map (d.l.app (S.obj X)) ≫
      T.map (T.map (S.μ.app X)) ≫ T.μ.app (S.obj X) := by
  refine ⟨rfl,?_,?_⟩
  · change (S.adj.comp (liftMonad d).adj).unit.app X = _
    rw [Adjunction.comp_unit_app, CategoryTheory.Monad.adj_unit, CategoryTheory.Monad.adj_unit]
    rfl
  change S.forget.map ((liftMonad d).forget.map ((S.adj.comp (liftMonad d).adj).counit.app _)) = _
  rw [Adjunction.comp_counit_app, CategoryTheory.Monad.adj_counit, CategoryTheory.Monad.adj_counit]
  change T.map (d.l.app (S.obj X) ≫ T.map (S.μ.app X)) ≫ T.μ.app _ = _
  rw [T.map_comp, Category.assoc]

-- An absolute coequalizer downstairs remains absolute after applying T.
def Absolute (D : WalkingParallelPair ⥤ C) : Prop :=
  ∀ P Q : C ⥤ C, PreservesColimit (D ⋙ P) Q

lemma creates (D : WalkingParallelPair ⥤ S.Algebra) (h : Absolute (D ⋙ S.forget)) :
    Nonempty (CreatesColimit D S.forget) := by
  have a : PreservesColimit (D ⋙ S.forget) S.toFunctor := h (𝟭 C) _
  have b := h S.toFunctor S.toFunctor
  exact ⟨inferInstance⟩

lemma preserves (D : WalkingParallelPair ⥤ S.Algebra) [HasColimit (D ⋙ S.forget)] (h : Absolute (D ⋙ S.forget)) :
    PreservesColimit D (lifted d) := by
  let := (creates D h).some
  have ht : PreservesColimit (D ⋙ S.forget) T.toFunctor := h (𝟭 C) _
  have hp : PreservesColimit D (lifted d ⋙ S.forget) :=
    inferInstanceAs (PreservesColimit D (S.forget ⋙ T.toFunctor))
  have ha : Absolute ((D ⋙ lifted d) ⋙ S.forget) := fun P Q => h (T.toFunctor ⋙ P) Q
  let := (creates _ ha).some
  exact preservesColimit_of_reflects_of_preserves _ S.forget

/-- cat.monads.distributive.proof, step 3. Lift the split coequalizer twice and apply Beck. -/
theorem comparison :
    (CategoryTheory.Monad.comparison (S.adj.comp (liftMonad d).adj)).IsEquivalence := by
  let U := (liftMonad d).forget
  let V := S.forget
  have : CategoryTheory.Monad.CreatesColimitOfIsSplitPair (U ⋙ V) := by
    constructor
    intro A B f g hs
    let D := parallelPair f g ⋙ U
    have h : Absolute (D ⋙ V) := by
      intro P Q
      apply @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ _ (diagramIsoParallelPair.{v} _).symm ?_
      change PreservesColimit (parallelPair (P.map ((U ⋙ V).map f))
        (P.map ((U ⋙ V).map g))) Q
      infer_instance
    have hc : HasColimit (D ⋙ V) := by
      rw [hasColimit_iff_of_iso (diagramIsoParallelPair.{v} _)]
      exact inferInstanceAs (HasCoequalizer ((U ⋙ V).map f) ((U ⋙ V).map g))
    have ht : PreservesColimit (D ⋙ V) T.toFunctor := h (𝟭 C) _
    have : HasColimit ((D ⋙ (liftMonad d).toFunctor) ⋙ V) :=
      inferInstanceAs (HasColimit ((D ⋙ V) ⋙ T.toFunctor))
    let := (creates D h).some
    have a : PreservesColimit D (liftMonad d).toFunctor := preserves d D h
    have b : PreservesColimit (D ⋙ (liftMonad d).toFunctor) (liftMonad d).toFunctor :=
      preserves d _ (fun P Q => h (T.toFunctor ⋙ P) Q)
    letI : CreatesColimit (parallelPair f g) U := CategoryTheory.Monad.forgetCreatesColimit _
    exact CategoryTheory.compCreatesColimit U V
  exact (CategoryTheory.Monad.monadicOfCreatesGSplitCoequalizers
    (S.adj.comp (liftMonad d).adj)).eqv

/-- cat.monads.distributive.proof, step 3. The lifted structure is exactly compatibility. -/
theorem compatible (A : S.Algebra) (t : T.obj A.A ⟶ A.A) :
    (∃ h : (liftMonad d).obj A ⟶ A, h.f = t ∧
      (liftMonad d).η.app A ≫ h = 𝟙 A ∧
      (liftMonad d).μ.app A ≫ h = (liftMonad d).map h ≫ h) ↔
    (T.η.app A.A ≫ t = 𝟙 A.A ∧ T.μ.app A.A ≫ t = T.map t ≫ t) ∧
    S.map t ≫ A.a = (d.l.app A.A ≫ T.map A.a) ≫ t := by
  constructor
  · rintro ⟨h,rfl,u,m⟩
    exact ⟨⟨congrArg (fun k => k.f) u, congrArg (fun k => k.f) m⟩, h.h⟩
  · rintro ⟨⟨u,m⟩,e⟩
    exact ⟨⟨t,e⟩, rfl, CategoryTheory.Monad.Algebra.Hom.ext u,
      CategoryTheory.Monad.Algebra.Hom.ext m⟩


/-- cat.monads.distributive.proof, step 3. The compatibility equation descends
along the split quotient used by the two colimit creations. -/
theorem descendEquation {B Z : C} (h : B ⟶ Z) (j : Z ⟶ B) (split : j ≫ h = 𝟙 Z)
    (s : S.obj B ⟶ B) (t : T.obj B ⟶ B) (a : S.obj Z ⟶ Z) (b : T.obj Z ⟶ Z)
    (sh : S.map h ≫ a = s ≫ h) (th : T.map h ≫ b = t ≫ h)
    (eq : S.map t ≫ s = d.l.app B ≫ T.map s ≫ t) :
    S.map b ≫ a = d.l.app Z ≫ T.map a ≫ b := by
  have ep : Epi (S.map (T.map h)) := by
    constructor
    intro W u v e
    have k := congrArg (fun r => S.map (T.map j) ≫ r) e
    rw [← Category.assoc, ← Category.assoc, ← S.map_comp, ← T.map_comp, split,
      T.map_id,S.map_id,Category.id_comp,Category.id_comp] at k
    exact k
  apply (cancel_epi (S.map (T.map h))).mp
  rw [← Category.assoc, ← S.map_comp, th, S.map_comp, Category.assoc, sh,
    ← Category.assoc, eq, natural_assoc, ← Category.assoc (T.map _),
    ← T.map_comp, sh, T.map_comp, Category.assoc, Category.assoc, Category.assoc, th]

/-- cat.monads.distributive.proof. Combined conclusions. -/
theorem certificate :
    (∀ X : C, (composite d).obj X = T.obj (S.obj X) ∧
    (composite d).η.app X = S.η.app X ≫ T.η.app (S.obj X) ∧
    (composite d).μ.app X = T.map (d.l.app (S.obj X)) ≫
      T.map (T.map (S.μ.app X)) ≫ T.μ.app (S.obj X)) ∧
    ((CategoryTheory.Monad.comparison (S.adj.comp (liftMonad d).adj)).IsEquivalence) ∧
    (∀ (A : S.Algebra) (t : T.obj A.A ⟶ A.A), (∃ h : (liftMonad d).obj A ⟶ A, h.f = t ∧
      (liftMonad d).η.app A ≫ h = 𝟙 A ∧
      (liftMonad d).μ.app A ≫ h = (liftMonad d).map h ≫ h) ↔
    (T.η.app A.A ≫ t = 𝟙 A.A ∧ T.μ.app A.A ≫ t = T.map t ≫ t) ∧
    S.map t ≫ A.a = (d.l.app A.A ≫ T.map A.a) ≫ t) :=
  ⟨formulas d, comparison d, compatible d⟩

end Arche.Lessons.Monads.Distributive
