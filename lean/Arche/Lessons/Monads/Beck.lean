import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Arche.Lessons.Monads.Beck

open CategoryTheory.Monad CategoryTheory.Monad.MonadicityInternal
universe v u w
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)

/-- cat.monads.beck.proof. An inverse on carriers commutes with the actions. -/
theorem inverse {T : CategoryTheory.Monad C} {A B : T.Algebra} (k : A ⟶ B)
    [IsIso k.f] : IsIso k := by
  have law : T.map (inv k.f) ≫ A.a = B.a ≫ inv k.f := by
    apply (cancel_mono k.f).mp
    rw [Category.assoc, ← k.h, ← Functor.map_comp_assoc, IsIso.inv_hom_id,
      T.map_id, id_comp, Category.assoc, IsIso.inv_hom_id, comp_id]
  exact ⟨⟨⟨inv k.f, law⟩, by ext1; exact IsIso.hom_inv_id _, by ext1; exact IsIso.inv_hom_id _⟩⟩


/-- cat.monads.beck.proof. Explicit split quotient calculation underlying
the cocone lift. The section gives all three cancellation laws. -/
theorem descent {T : CategoryTheory.Monad C} {A B : T.Algebra} (g f : A ⟶ B)
    {Z : C} (h : B.A ⟶ Z) (r : IsSplitCoequalizer g.f f.f h) :
    ∃ z : T.obj Z ⟶ Z, T.map h ≫ z = B.a ≫ h ∧
      T.η.app Z ≫ z = 𝟙 Z ∧ T.μ.app Z ≫ z = T.map z ≫ z ∧
      ∀ (P : T.Algebra) (k : B ⟶ P) (l : Z ⟶ P.A), h ≫ l = k.f →
        T.map l ≫ P.a = z ≫ l := by
  have eq : T.map g.f ≫ B.a ≫ h = T.map f.f ≫ B.a ≫ h := by
    rw [← Category.assoc, ← Category.assoc, g.h, f.h, Category.assoc,
      Category.assoc, r.condition]
  let d := (r.map T.toFunctor).isCoequalizer
  let z : T.obj Z ⟶ Z := d.desc (Cofork.ofπ _ eq)
  have hz : T.map h ≫ z = B.a ≫ h := Cofork.IsColimit.π_desc d
  have cancel {P Q R : C} {p : P ⟶ Q} {s : Q ⟶ P} (hs : s ≫ p = 𝟙 Q)
      {u v : Q ⟶ R} (e : p ≫ u = p ≫ v) : u = v := by
    simpa only [← Category.assoc,hs,id_comp] using congrArg (s ≫ ·) e
  refine ⟨z,hz,?_,?_,?_⟩
  · apply cancel r.rightSection_π
    rw [show h ≫ T.η.app Z ≫ z = T.η.app B.A ≫ T.map h ≫ z from
      T.η.naturality_assoc h z, hz, ← Category.assoc, B.unit]
    exact (id_comp h).trans (comp_id h).symm
  · apply cancel ((r.map T.toFunctor).map T.toFunctor).rightSection_π
    rw [show T.map (T.map h) ≫ T.μ.app Z ≫ z = T.μ.app B.A ≫ T.map h ≫ z from
      T.μ.naturality_assoc h z, hz, ← Functor.map_comp_assoc, hz, Functor.map_comp,
      Category.assoc, hz, ← Category.assoc, B.assoc, Category.assoc]
  · intro P k l e
    apply cancel (r.map T.toFunctor).rightSection_π
    rw [← Functor.map_comp_assoc, e, k.h, ← Category.assoc, hz, Category.assoc, e]

lemma unitFormula {T : CategoryTheory.Monad C} (A : T.Algebra)
    {Z : C} (q : T.obj A.A ⟶ Z) (e : T.map A.a ≫ q = T.μ.app A.A ≫ q) :
    A.a ≫ T.η.app A.A ≫ q = q := by
  rw [show A.a ≫ T.η.app A.A ≫ q = T.η.app _ ≫ T.map A.a ≫ q from
    T.η.naturality_assoc A.a q, e, ← Category.assoc, T.left_unit]
  exact id_comp q

/-- cat.monads.beck.proof. Lift a split quotient along the comparison.
The general cocone construction descends the action through T(h) and
checks the algebra laws on h and TT(h). -/
theorem necessary (e : (comparison a).IsEquivalence) :
    G.ReflectsIsomorphisms ∧ HasCoequalizerOfIsSplitPair G ∧
    Nonempty (PreservesColimitOfIsSplitPair G) := by
  let : MonadicRightAdjoint G := ⟨F,a,e⟩
  let reflectsAction : a.toMonad.forget.ReflectsIsomorphisms :=
    ⟨fun k hk => by change IsIso k.f at hk; exact inverse k⟩
  have reflect : G.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (comparisonForget a)
  have lift : ∀ {A B : D} (f g : A ⟶ B) [G.IsSplitPair f g],
      CreatesColimit (parallelPair f g) G := by
    intro A B f g split
    apply +allowSynthFailures monadicCreatesColimitOfPreservesColimit
    all_goals
      apply @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ _ (diagramIsoParallelPair.{v} _).symm ?_
      dsimp
      infer_instance
  have downstairs : ∀ {A B : D} (f g : A ⟶ B) [G.IsSplitPair f g],
      HasColimit (parallelPair f g ⋙ G) := by
    intro A B f g split
    let downstairsPair : HasColimit (parallelPair ((parallelPair f g ⋙ G).map WalkingParallelPairHom.left)
        ((parallelPair f g ⋙ G).map WalkingParallelPairHom.right)) :=
      inferInstanceAs (HasCoequalizer (G.map f) (G.map g))
    exact hasColimit_of_iso (diagramIsoParallelPair (parallelPair f g ⋙ G))
  refine ⟨reflect, ⟨?_⟩, ⟨⟨?_⟩⟩⟩
  · intro A B f g split
    let := lift f g
    let := downstairs f g
    exact hasColimit_of_created _ G
  · intro A B f g split
    let := lift f g
    let := downstairs f g
    infer_instance

section
variable [HasCoequalizerOfIsSplitPair G]

/-- cat.monads.beck.proof. The defining pair splits after applying G,
and the coequalizer represents maps of algebras by transposition. -/
theorem represented (A : a.toMonad.Algebra) (B : D) :
    G.IsSplitPair (F.map A.a) (a.counit.app (F.obj A.A)) ∧
    Nonempty ((coequalizer (F.map A.a) (a.counit.app (F.obj A.A)) ⟶ B) ≃
      (A ⟶ (comparison a).obj B)) := by
  refine ⟨⟨_, A.a, ⟨beckSplitCoequalizer A⟩⟩, ⟨?_⟩⟩
  -- Restrict the adjunction bijection to the two equalities.
  refine (Cofork.IsColimit.homIso (colimit.isColimit
    (parallelPair (F.map A.a) (a.counit.app (F.obj A.A)))) B).trans ?_
  let P := fun u : A.A ⟶ G.obj B =>
    G.map (F.map u) ≫ G.map (a.counit.app B) = A.a ≫ u
  let pack : {u // P u} ≃ (A ⟶ (comparison a).obj B) :=
    { toFun := fun u => ⟨u.val,u.prop⟩
      invFun := fun k => ⟨k.f,k.h⟩ }
  refine Equiv.trans ?_ pack
  refine (a.homEquiv _ _).subtypeEquiv ?_
  intro k
  unfold P
  rw [← (a.homEquiv _ _).injective.eq_iff, a.homEquiv_naturality_left,
    a.homEquiv_unit, a.homEquiv_unit, G.map_comp]
  dsimp
  rw [a.right_triangle_components_assoc, ← G.map_comp, F.map_comp, Category.assoc,
    a.counit_naturality, a.left_triangle_components_assoc, eq_comm]

variable [PreservesColimitOfIsSplitPair G] [G.ReflectsIsomorphisms]

/-- cat.monads.beck.proof. Both comparison maps are determined by
their composites with coequalizer projections. -/
theorem sufficient : (comparison a).IsEquivalence := by
  let L := comparisonAdjunction a
  have units : ∀ A, IsIso (L.unit.app A) := by
    intro A
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ a.toMonad.forget ?_ _
    change IsIso ((comparisonAdjunction a).unit.app A).f
    have hu : ((comparisonAdjunction a).unit.app A).f =
        (beckCoequalizer A).desc (unitCofork A) := by
      apply Cofork.IsColimit.hom_ext (beckCoequalizer A)
      rw [Cofork.IsColimit.π_desc, comparisonAdjunction_unit_f_aux, a.homEquiv_unit]
      exact unitFormula A (unitCofork A).π (unitCofork A).condition
    rw [hu]
    exact (IsColimit.coconePointUniqueUpToIso (beckCoequalizer A)
      (unitColimitOfPreservesCoequalizer A)).isIso_hom
  have counits : ∀ B, IsIso (L.counit.app B) := by
    intro B
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ G ?_ _
    let A := (comparison a).obj B
    let i := IsColimit.coconePointUniqueUpToIso
      (unitColimitOfPreservesCoequalizer A) (beckCoequalizer A)
    have hi : G.map (L.counit.app B) = i.hom := by
      apply Cofork.IsColimit.hom_ext (unitColimitOfPreservesCoequalizer A)
      unfold i
      change _ = (unitCofork A).π ≫ (unitColimitOfPreservesCoequalizer A).desc (beckCofork A)
      rw [Cofork.IsColimit.π_desc]
      unfold L
      rw [unitCofork_π, ← G.map_comp, comparisonAdjunction_counit_app]
      exact congrArg G.map (colimit.ι_desc (counitCofork a B) WalkingParallelPair.one)
    rw [hi]
    infer_instance
  exact L.toEquivalence.isEquivalence_inverse
end

/-- cat.monads.beck.proof. Beck's criterion for the given adjunction. -/
theorem certificate : (comparison a).IsEquivalence ↔
    G.ReflectsIsomorphisms ∧ HasCoequalizerOfIsSplitPair G ∧
    Nonempty (PreservesColimitOfIsSplitPair G) := by
  refine ⟨necessary a, ?_⟩
  rintro ⟨reflect,existsQ,⟨preserves⟩⟩
  exact sufficient a

