import Arche.Lessons.Category.Evaluation

namespace Arche.Lessons.Category.EvaluationBoundary
open Arche.Evaluation
universe u v w

/-- x.cat.exponentials.boundary.solution. With no names both functions are unique. -/
theorem noNames (A : Type u) (B : Type v) (C : Type w) [IsEmpty A] :
    (∃! _ : A × B → C, True) ∧ (∃! _ : A → B → C, True) :=
  ⟨⟨fun p => isEmptyElim p.1, trivial, fun _ _ => funext fun p => isEmptyElim p.1⟩,
   ⟨fun a => isEmptyElim a, trivial, fun _ _ => funext fun a => isEmptyElim a⟩⟩

/-- x.cat.exponentials.boundary.solution. Silence, finite readers and countable codes. -/
theorem boundary_exercise :
    ((∀ A : Type u, Silence A) ∧
      ∀ (A : Type u) (B : Type v) (C : Type w) [IsEmpty A],
        (∃! _ : A × B → C, True) ∧ (∃! _ : A → B → C, True)) ∧
    (∀ (B : Type v) (C : Type w) [Finite B] [Finite C], FiniteTest.{u,v,w} B C) ∧
    CountObstruction.{u} :=
  ⟨⟨silent, noNames⟩, finiteReader, countFailure⟩

end Arche.Lessons.Category.EvaluationBoundary
