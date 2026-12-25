import Arche.Lessons.First.W1Types.Trees
import Mathlib.Data.Fin.Basic

set_option autoImplicit false

/-!
Certificate for part 3 of the exercise "Full and empty" of
`dev.logic.objects.constructors.a-world-of-points`, and for the margin note about the clock with three
hours in the section "A world of points". As in `Claim5`, Lean refuses the type `D`, so it stands as an
assumption, and the type of an equation is the inductive type `Id` of `logic.typed.paths`.
-/

namespace Arche.Developments.AWorldOfPoints.Claim7
open Arche.Lessons.First.W1Types
open Paths (Id)
open Trees (WithConstructors)

universe u

/-- `w = λ x. λ y. r x x x` -/
def feed {D : Type u} (r : D → D → D → Empty) : D → D → Empty := fun x _ => r x x x

/-- `w (c w) (c w)`, an element of `0`. That `r (c f) = f` is not needed for this. -/
def absurdity {D : Type u} (c : (D → D → Empty) → D) (r : D → D → D → Empty) : Empty :=
  feed r (c (feed r)) (c (feed r))

/-- The list with the one constructor `c`, which takes an argument `f : D → (D → 0)` -/
abbrev twice : List (Type u → Type u) := [fun D => D → D → Empty]

/-- The definition of `r` by cases: for `c f` take `f`. -/
def body (X : WithConstructors.{u} twice) :
    ∀ (i : Fin (twice.{u}).length), twice.get i X.T → X.T → X.T → Empty
  | ⟨0, _⟩ => fun f => f

/-- With definitions by cases one has `c` and `r` with `r (c f) = f`. -/
theorem taken_apart (X : WithConstructors.{u} twice) :
    ∃ (c : (X.T → X.T → Empty) → X.T) (r : X.T → X.T → X.T → Empty),
      Nonempty (∀ f, Id (r (c f)) f) :=
  ⟨X.build ⟨0, by decide⟩, X.byCases (C := fun _ => X.T → X.T → Empty) (body X),
    ⟨X.compute (C := fun _ => X.T → X.T → Empty) (body X) ⟨0, by decide⟩⟩⟩

/-- The certificate. -/
theorem certificate :
    -- a type with the constructor `c` and with definitions by cases has `r` with `r (c f) = f`
    (∀ X : WithConstructors.{u} twice, ∃ (c : (X.T → X.T → Empty) → X.T)
      (r : X.T → X.T → X.T → Empty), Nonempty (∀ f, Id (r (c f)) f)) ∧
    -- `w x y = r x x x`, and `w (c w) (c w)` is an element of `0`
    (∀ (D : Type u) (c : (D → D → Empty) → D) (r : D → D → D → Empty), (∀ f, Id (r (c f)) f) →
      ∃ (w : D → D → Empty) (z : Empty), (w = fun x _ => r x x x) ∧ z = w (c w) (c w)) ∧
    -- so no type has such `c` and `r`, and no type has the constructor `c`
    (∀ D : Type u, ¬ ∃ (c : (D → D → Empty) → D) (r : D → D → D → Empty),
      Nonempty (∀ f, Id (r (c f)) f)) ∧
    ¬ Nonempty (WithConstructors.{u} twice) ∧
    -- on a clock with three hours no function has the values `P 0 = 0` and `P (s n) = n`
    ¬ ∃ P : Fin 3 → Fin 3, P 0 = 0 ∧ ∀ n, P (n + 1) = n := by
  refine ⟨taken_apart, fun D c r _ => ⟨feed r, absurdity c r, rfl, rfl⟩,
    fun D ⟨c, r, _⟩ => (absurdity c r).elim, fun ⟨X⟩ => ?_, fun ⟨P, h0, hs⟩ => ?_⟩
  · obtain ⟨c, r, -⟩ := taken_apart X
    exact (absurdity c r).elim
  · -- `0 = P 0 = P (s 2) = 2`
    have h : (0 : Fin 3) = 2 := h0.symm.trans (hs 2)
    exact absurd h (by decide)

end Arche.Developments.AWorldOfPoints.Claim7
