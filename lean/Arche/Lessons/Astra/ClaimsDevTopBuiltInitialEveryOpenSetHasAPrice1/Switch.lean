import Arche.Lessons.Sierpinski
import Mathlib.Topology.Separation.Basic

namespace Arche.Lessons.Astra.ClaimsDevTopBuiltInitialEveryOpenSetHasAPrice1.Switch

open Topology Set Arche.Sierpinski

/-- False denotes off, true denotes on. -/
abbrev S := key true

variable {X : Type*}

theorem out (T : TopologicalSpace X) (g : Bool → X) :
    Continuous[S, T] g ↔ ∀ U, IsOpen[T] U → g false ∈ U → g true ∈ U :=
  @continuous_def _ _ S T g

theorem only_constants (T : TopologicalSpace X) [Finite X] :
    (∀ g : Bool → X, Continuous[S, T] g → ∃ x, ∀ b, g b = x) ↔
      ∀ U, IsOpen[T] U := by
  constructor
  · intro h
    have : T1Space X := by
      apply t1Space_iff_specializes_imp_eq.mpr
      intro x y hxy
      let g : Bool → X := fun b => if b then x else y
      have cont : Continuous[S, T] g := (out T g).mpr (specializes_iff_forall_open.mp hxy)
      obtain ⟨z,hz⟩ := h g cont
      exact (hz true).trans (hz false).symm
    exact fun U => isOpen_discrete U
  · intro h g hg
    have eq : g true = g false := (out T g).mp hg _ (h {g false}) rfl
    exact ⟨g false, fun b => by cases b <;> simp [eq]⟩

theorem certificate :
    (∀ V, IsOpen[S] V ↔ V = ∅ ∨ V = {true} ∨ V = univ) ∧
    (∀ (T : TopologicalSpace X) (f : X → Bool),
      Continuous[T, S] f ↔ IsOpen[T] {x | f x = true}) ∧
    (∀ (T : TopologicalSpace X) (g : Bool → X),
      Continuous[S, T] g ↔ ∀ U, IsOpen[T] U → g false ∈ U → g true ∈ U) ∧
    (∀ T T' : TopologicalSpace X, (∀ U, IsOpen[T] U → IsOpen[T'] U) →
      {f : X → Bool | Continuous[T, S] f} ⊆ {f | Continuous[T', S] f} ∧
      {g : Bool → X | Continuous[S, T'] g} ⊆ {g | Continuous[S, T] g}) ∧
    (∀ [Finite X] (T : TopologicalSpace X),
      (∀ g : Bool → X, Continuous[S, T] g → ∃ x, ∀ b, g b = x) ↔
      ∀ U, IsOpen[T] U) := by
  refine ⟨opens true, fun T f => test true f, out, ?_, fun T => only_constants T⟩
  intro T T' h
  constructor
  · intro f hf
    exact (@test X T' true f).mpr (h _ ((@test X T true f).mp hf))
  · intro g hg
    exact (out T g).mpr fun U hu => (out T' g).mp hg U (h U hu)

end Arche.Lessons.Astra.ClaimsDevTopBuiltInitialEveryOpenSetHasAPrice1.Switch
