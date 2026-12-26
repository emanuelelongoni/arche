import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic

/-!
Films and paths of maps. A topology on `C(X, Y)` may let every film pass, and it may let only films
pass. At most one topology does both.
-/

namespace Arche.Lessons.Next.N4Mapping.OneTopology
set_option linter.dupNamespace false
open Set Topology

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The picture `g_z` of the film `g : X × Z → Y` at the parameter `z`. -/
def picture {Z : Type w} [TopologicalSpace Z] (g : C(X × Z, Y)) (z : Z) : C(X, Y) :=
  ⟨fun x => g (x, z), g.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The topology `T` on `C(X, Y)` lets every film pass (parameter spaces in the universe `w`). -/
def EveryFilm (T : TopologicalSpace C(X, Y)) : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] (g : C(X × Z, Y)), Continuous[_, T] (picture g)

/-- The topology `T` on `C(X, Y)` lets only films pass (parameter spaces in the universe `w`). -/
def OnlyFilms (T : TopologicalSpace C(X, Y)) : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] (a : Z → C(X, Y)), Continuous[_, T] a →
    Continuous fun p : X × Z => a p.2 p.1

/-- For `T` the continuous maps `Z → C(X, Y)` are exactly the maps `z ↦ g_z` of films `g`. -/
def ExactlyFilms (T : TopologicalSpace C(X, Y)) : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] (a : Z → C(X, Y)),
    Continuous[_, T] a ↔ ∃ g : C(X × Z, Y), a = picture g

/-- The evaluation `(x, f) ↦ f x` is continuous on `X × C(X, Y)`, where `C(X, Y)` has the topology
`T`. -/
def EvaluationContinuous (T : TopologicalSpace C(X, Y)) : Prop :=
  Continuous[@instTopologicalSpaceProd _ _ _ T, _] fun p : X × C(X, Y) => p.2 p.1

/-- "Exactly the films" is "every film" together with "only films". -/
theorem exactly_iff (T : TopologicalSpace C(X, Y)) :
    ExactlyFilms.{u, v, w} T ↔ EveryFilm.{u, v, w} T ∧ OnlyFilms.{u, v, w} T := by
  constructor
  · intro h
    refine ⟨fun Z _ g => (h Z _).2 ⟨g, rfl⟩, fun Z _ a ha => ?_⟩
    obtain ⟨g, rfl⟩ := (h Z a).1 ha
    exact g.continuous
  · rintro ⟨h₁, h₂⟩ Z _ a
    refine ⟨fun ha => ⟨⟨_, h₂ Z a ha⟩, rfl⟩, ?_⟩
    rintro ⟨g, rfl⟩
    exact h₁ Z g

/-- Step 1, first half: take `Z = C(X, Y)` and the identity. -/
theorem evaluation_of_only {T : TopologicalSpace C(X, Y)} (h : OnlyFilms.{u, v, max u v} T) :
    EvaluationContinuous T :=
  @h C(X, Y) T id (@continuous_id _ T)

/-- Step 1, second half: the film of `a` is the evaluation after `(x, z) ↦ (x, a z)`. -/
theorem only_of_evaluation {T : TopologicalSpace C(X, Y)} (h : EvaluationContinuous T) :
    OnlyFilms.{u, v, w} T := by
  intro Z _ a ha
  have e : Continuous fun p : X × Z => (p.1, a p.2) :=
    continuous_fst.prodMk (ha.comp continuous_snd)
  exact Continuous.comp h e

/-- Step 2: the evaluation is a film with the parameter space `C(X, Y)` with `T`. Since `S` lets it
pass, the identity from `T` to `S` is continuous. -/
theorem open_of_every_of_only {S T : TopologicalSpace C(X, Y)}
    (hS : EveryFilm.{u, v, max u v} S) (hT : OnlyFilms.{u, v, max u v} T) {A : Set C(X, Y)}
    (hA : IsOpen[S] A) : IsOpen[T] A := by
  have hid : Continuous[T, S] (fun f : C(X, Y) => f) :=
    @hS C(X, Y) T (@ContinuousMap.mk _ _ (@instTopologicalSpaceProd _ _ _ T) _ _
      (evaluation_of_only hT))
  exact (@continuous_def _ _ T S _).1 hid A hA

/-- `top.mapping.one-topology`, certifies `top.mapping.one-topology.proof`. For topologies on
`C(X, Y)`: (a) `T` lets only films pass if and only if the evaluation is continuous, and then this
holds for parameter spaces in every universe; (b) if `S` lets every film pass and `T` lets only films
pass, every set open for `S` is open for `T`; (c) at most one topology lets exactly the films pass. -/
theorem one_topology (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    ((∀ T : TopologicalSpace C(X, Y), OnlyFilms.{u, v, max u v} T ↔ EvaluationContinuous T) ∧
      ∀ T : TopologicalSpace C(X, Y), EvaluationContinuous T → OnlyFilms.{u, v, w} T) ∧
    (∀ S T : TopologicalSpace C(X, Y), EveryFilm.{u, v, max u v} S → OnlyFilms.{u, v, max u v} T →
      ∀ A, IsOpen[S] A → IsOpen[T] A) ∧
    ∀ S T : TopologicalSpace C(X, Y), ExactlyFilms.{u, v, max u v} S →
      ExactlyFilms.{u, v, max u v} T → S = T := by
  refine ⟨⟨fun T => ⟨evaluation_of_only, only_of_evaluation⟩, fun T => only_of_evaluation⟩,
    fun S T hS hT A => open_of_every_of_only hS hT, fun S T hS hT => ?_⟩
  obtain ⟨hS₁, hS₂⟩ := (exactly_iff S).1 hS
  obtain ⟨hT₁, hT₂⟩ := (exactly_iff T).1 hT
  exact TopologicalSpace.ext (funext fun A => propext
    ⟨open_of_every_of_only hS₁ hT₂, open_of_every_of_only hT₁ hS₂⟩)

end Arche.Lessons.Next.N4Mapping.OneTopology
