import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.FalseMonadic

open TopCat

/-- cat.adjunction.false-monadic.witness: the counit is continuous out of
the discrete space. Both induced structure maps are identities. -/
def discreteAdj : discrete ⊣ forget TopCat.{0} where
  unit := 𝟙 _
  counit := { app X := TopCat.ofHom (X := discrete.obj X) ⟨id, continuous_bot⟩ }

/-- cat.adjunction.false-monadic.witness: evaluation is forced by the unit. -/
theorem identityData :
    discreteAdj.toMonad.toFunctor = 𝟭 (Type) ∧
    (∀ X, discreteAdj.toMonad.η.app X = 𝟙 X) ∧
    (∀ X, discreteAdj.toMonad.μ.app X = 𝟙 X) ∧
    ∀ B : discreteAdj.toMonad.Algebra, B.a = 𝟙 B.A := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun B => ?_⟩
  exact (Category.id_comp B.a).symm.trans B.unit

abbrev K := CategoryTheory.Monad.comparison discreteAdj

/-- cat.adjunction.false-monadic.witness: all functions respect the forced actions. -/
def liftMap (A B : discreteAdj.toMonad.Algebra) (f : A.A ⟶ B.A) : A ⟶ B where
  f := f
  h := by
    change f ≫ B.a = A.a ≫ f
    rw [identityData.2.2.2 A, identityData.2.2.2 B]
    rfl

/-- cat.adjunction.false-monadic.witness: the forgetful functor identifies
the algebra category with sets and the comparison with underlying points. -/
theorem identification :
    discreteAdj.toMonad.forget.IsEquivalence ∧
    K ⋙ discreteAdj.toMonad.forget = forget TopCat.{0} := by
  let U := discreteAdj.toMonad.forget
  have full : U.Full := ⟨fun {A B} f => ⟨liftMap A B f, rfl⟩⟩
  have ess : U.EssSurj := ⟨fun X => ⟨discreteAdj.toMonad.free.obj X, ⟨Iso.refl X⟩⟩⟩
  have faithful : U.Faithful := by unfold U; infer_instance
  exact ⟨show U.IsEquivalence from ⟨by assumption, by assumption, by assumption⟩, rfl⟩

/-- cat.adjunction.false-monadic.witness: fullness fails on the identity of the reals. -/
theorem notFull : ¬ K.Full := by
  intro full
  let X := TopCat.of ℝ
  let Y := discrete.obj ℝ
  let f := liftMap (K.obj X) (K.obj Y) (𝟙 ℝ)
  obtain ⟨g, hg⟩ := K.map_surjective f
  have point (x : ℝ) : g x = x := by
    exact congrArg (fun h : K.obj X ⟶ K.obj Y => h.f x) hg
  have op : IsOpen ({(0 : ℝ)} : Set Y) := by
    change @IsOpen ℝ ⊥ {0}
    trivial
  have pre := op.preimage g.hom.continuous
  have eq : g ⁻¹' ({(0 : ℝ)} : Set Y) = ({0} : Set ℝ) := by
    ext x
    change g x = (0 : ℝ) ↔ x = 0
    rw [point]
    rfl
  rw [eq] at pre
  exact not_isOpen_singleton (0 : ℝ) pre

/-- cat.adjunction.false-monadic.witness: the comparison cannot be an equivalence. -/
theorem notEquivalence : ¬ K.IsEquivalence := by
  intro h
  exact notFull (inferInstance : K.Full)
end Arche.Lessons.Adjunctions.FalseMonadic
