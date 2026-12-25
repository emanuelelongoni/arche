import Arche.Lessons.First.W1Sentences.Quantifiers

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim3

open Arche.Lessons.First.W1Sentences Syntax Function

/-!
Certificate for the claim `m3` of `dev.logic.sentences.quantifiers.always-awake`, stated in the section
"The rota".

Formulas, structures and truth are those of the certificate of `logic.sentences.quantifiers`, from which
the first part is taken. `update (update a y m) x (g m)` is the assignment `a`, except that `y` is given
`m` and `x` is given `g m`.
-/

universe u v w

/-- "For each there is one" says that there is a rota. -/
theorem rota {X : Type u} {Y : Type v} (W : X → Y → Prop) :
    (∀ y, ∃ x, W x y) ↔ ∃ g : Y → X, ∀ y, W (g y) y :=
  ⟨fun h => ⟨fun y => (h y).choose, fun y => (h y).choose_spec⟩, fun ⟨g, hg⟩ y => ⟨g y, hg y⟩⟩

/-- "One for all" says that there is a constant rota. -/
theorem constant_rota {X : Type u} {Y : Type v} [Nonempty Y] (W : X → Y → Prop) :
    (∃ x, ∀ y, W x y) ↔ ∃ g : Y → X, (∀ y y', g y = g y') ∧ ∀ y, W (g y) y := by
  constructor
  · rintro ⟨x₀, h⟩
    exact ⟨fun _ => x₀, fun _ _ => rfl, h⟩
  · rintro ⟨g, hc, hg⟩
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨g y₀, fun y => hc y y₀ ▸ hg y⟩

/-- The claim `m3`. -/
theorem certificate :
    -- the atom: a formula `φ` in a structure `S` on a non-empty set `M`, two different variables `x`
    -- and `y`, and fixed values `a` for all other variables
    (∀ (L : Language.{u, v}) (M : Type w) (_ : Nonempty M) (S : Str L M) (a : ℕ → M) (φ : Formula L)
      (x y : ℕ), x ≠ y →
      ((Formula.all y (.ex x φ)).Holds S a ↔
        ∃ g : M → M, ∀ m, φ.Holds S (update (update a y m) x (g m))) ∧
      ((Formula.ex x (.all y φ)).Holds S a ↔
        ∃ g : M → M, (∃ n, ∀ m, g m = n) ∧ ∀ m, φ.Holds S (update (update a y m) x (g m)))) ∧
    -- the same for two types
    (∀ (X : Type u) (Y : Type v) (W : X → Y → Prop),
      ((∀ y, ∃ x, W x y) ↔ ∃ g : Y → X, ∀ y, W (g y) y) ∧
      (Nonempty Y →
        ((∃ x, ∀ y, W x y) ↔ ∃ g : Y → X, (∀ y y', g y = g y') ∧ ∀ y, W (g y) y))) ∧
    -- "the false step says that each map is constant"
    ∀ (X : Type u) (Y : Type v), Nonempty Y →
      ((∀ W : X → Y → Prop, (∀ y, ∃ x, W x y) → ∃ x, ∀ y, W x y) ↔
        ∀ (g : Y → X) (y y' : Y), g y = g y') := by
  refine ⟨fun L M _ S a φ => (Quantifiers.quantifiers S a φ).2.2.1,
    fun X Y W => ⟨rota W, fun _ => constant_rota W⟩, fun X Y _ => ⟨fun h g y y' => ?_, fun h W hW => ?_⟩⟩
  · obtain ⟨x, hx⟩ := h (fun x y => x = g y) fun y => ⟨g y, rfl⟩
    exact (hx y).symm.trans (hx y')
  · obtain ⟨g, hg⟩ := (rota W).1 hW
    exact (constant_rota W).2 ⟨g, h g, hg⟩

end Arche.Developments.AlwaysAwake.Claim3
