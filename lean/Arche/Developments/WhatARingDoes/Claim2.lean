import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"Adding maps, and doing one after the other".

`f`, `g`, `h` are arbitrary maps `A → A`. Their sum is taken value by value, `(f + g) a = f a + g a`,
and the product `fg` of the reading is `f ∘ g`.
-/

/-- The step to the right, `(x, y) ↦ (x + 1, y)`. -/
def step (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + 1, v.2)

/-- The claim `m2`. -/
theorem certificate :
    (∀ (A : Type*) [AddCommGroup A],
      -- `(f + g)h = fh + gh` for all maps
      (∀ f g h : A → A, (f + g) ∘ h = f ∘ h + g ∘ h) ∧
      -- `f(g + h) = fg + fh` for all `g` and `h` iff `f` is additive
      (∀ f : A → A, (∀ g h : A → A, f ∘ (g + h) = f ∘ g + f ∘ h) ↔
        ∀ u v : A, f (u + v) = f u + f v)) ∧
    -- the step to the right is not additive
    (¬ ∀ u v : ℤ × ℤ, step (u + v) = step u + step v) ∧
    -- and with `g = h = 1` the rule fails for it at every point
    (∀ v : ℤ × ℤ, (step ∘ (id + id)) v ≠ (step ∘ id + step ∘ id) v) := by
  refine ⟨fun A _ => ⟨fun f g h => rfl, fun f => ⟨fun H u v => ?_, fun H g h => ?_⟩⟩, ?_, ?_⟩
  · exact congrFun (H (fun _ => u) (fun _ => v)) 0
  · exact funext fun a => H (g a) (h a)
  · intro H
    exact absurd (H 0 0) (by decide)
  · intro v H
    have h1 : v.1 + v.1 + 1 = (v.1 + 1) + (v.1 + 1) := congrArg Prod.fst H
    omega

end Arche.Developments.WhatARingDoes.Claim2
