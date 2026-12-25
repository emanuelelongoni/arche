import Mathlib.Logic.Function.Basic

set_option autoImplicit false

namespace Arche.Developments.TheWayBack.Claim6

/-!
Certificate for the claim `m6` of `dev.set.maps.composite.the-way-back`, the problem "Injective,
without naming an element". The sets `X`, `Y` and `S` may lie in three different universes.
-/

open Function

universe u v w

/-- An injective map can be cancelled on the left. -/
theorem cancel {X : Type u} {Y : Type v} {f : X → Y} (inj : Injective f) (S : Type w)
    (u v : S → X) (h : f ∘ u = f ∘ v) : u = v :=
  funext fun s => inj (congrFun h s)

/-- One set `S` with one element is enough: `u` sends it to `x`, and `v` sends it to `x'`. -/
theorem injective_of_one {X : Type u} {Y : Type v} {f : X → Y} (S : Type w) (one : ∃! _s : S, True)
    (h : ∀ u v : S → X, f ∘ u = f ∘ v → u = v) : Injective f := by
  intro x x' e
  obtain ⟨s, _⟩ := one
  exact congrFun (h (fun _ => x) (fun _ => x') (funext fun _ => e)) s

/-- The claim `m6`. -/
theorem certificate (X : Type u) (Y : Type v) (f : X → Y) :
    -- injective means: `f ∘ u = f ∘ v` implies `u = v`, for all sets `S` and all `u, v : S → X`
    (Injective f ↔ ∀ (S : Type w) (u v : S → X), f ∘ u = f ∘ v → u = v) ∧
    -- it is enough to demand this for any one set `S` with exactly one element
    ∀ S : Type w, (∃! _s : S, True) →
      (Injective f ↔ ∀ u v : S → X, f ∘ u = f ∘ v → u = v) :=
  ⟨⟨cancel, fun h => injective_of_one PUnit ⟨⟨⟩, trivial, fun _ _ => rfl⟩ (h PUnit)⟩,
    fun S one => ⟨fun inj => cancel inj S, injective_of_one S one⟩⟩

end Arche.Developments.TheWayBack.Claim6
