import Arche.Lessons.First.W1Types.Trees

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.logic.objects.constructors.a-world-of-points`, stated in the
section "What harm can there be in giving names?". It uses the certificate of
`logic.typed.false-constructors`. Lean refuses the type `D`, so it stands as an assumption. The
computation is that of terms with one variable `x`: `start` is `w (c w)` and `middle` is
`(r (c w)) (c w)`.
-/

namespace Arche.Developments.AWorldOfPoints.Claim5
open Arche.Lessons.First.W1Types
open Paths (Id)
open Trees

universe u

/-- The claim `m5`. -/
theorem certificate :
    -- a type with the constructor `c` and with definitions by cases has `r` with `r (c f) = f`
    (∀ X : WithConstructors.{u} refuters,
      ∃ r : X.T → X.T → Empty, Nonempty (∀ f, Id (r (con X f)) f)) ∧
    -- `w x = (r x) x`, and `w (c w)` is an element of `0`
    (∀ (D : Type u) (c : (D → Empty) → D) (r : D → D → Empty),
      ∃ (w : D → Empty) (z : Empty), (w = fun x => r x x) ∧ z = w (c w)) ∧
    -- so no type has such `c` and `r`, and no type has the constructor `c`
    (∀ D : Type u, ¬ ∃ (c : (D → Empty) → D) (r : D → D → Empty), Nonempty (∀ f, Id (r (c f)) f)) ∧
    ¬ Nonempty (WithConstructors.{u} refuters) ∧
    -- not everything goes
    ¬ Claim.{u} ∧
    -- `w (c w)` goes to `(r (c w)) (c w)`, this goes back to `w (c w)`, there is no other step, and
    -- the computation never ends
    ((∀ t, Step start t ↔ t = middle) ∧ (∀ t, Step middle t ↔ t = start) ∧
      ∀ t, Relation.ReflTransGen Step start t → ∃ t', Step t t') :=
  have ⟨h1, h2, ⟨h3⟩, h4, h5⟩ := false_constructors.{u}
  ⟨h1, h2, fun _ ⟨c, r, _⟩ => (paradox c r).elim, fun ⟨X⟩ => (h3 X).elim, h4, h5⟩

end Arche.Developments.AWorldOfPoints.Claim5
