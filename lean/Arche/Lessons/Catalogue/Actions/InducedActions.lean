import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! The actions that an action on `X` gives on subsets, on tuples and on functions. -/

namespace Arche.Lessons.Catalogue.Actions.InducedActions

/-- The two axioms of a left action, for a rule `act`. -/
def IsLeftAction {G Y : Type*} [Group G] (act : G → Y → Y) : Prop :=
  (∀ y, act 1 y = y) ∧ ∀ g h y, act (g * h) y = act g (act h y)

variable {G X : Type*} [Group G] [MulAction G X]

/-- `gS = {gx : x ∈ S}`. -/
def onSubsets (g : G) (S : Set X) : Set X := {y | ∃ x ∈ S, g • x = y}

lemma onSubsets_size (g : G) (S : Set X) : (onSubsets g S).encard = S.encard :=
  (MulAction.injective g).encard_image S

/-- The restriction to the subsets with `k` elements. -/
def onKSubsets (k : ℕ) (g : G) (S : {S : Set X // S.encard = k}) : {S : Set X // S.encard = k} :=
  ⟨onSubsets g S.1, (onSubsets_size g S.1).trans S.2⟩

/-- `g(x₁, …, x_k) = (gx₁, …, gx_k)`. -/
def onTuples (k : ℕ) (g : G) (x : Fin k → X) : Fin k → X := fun i => g • x i

/-- `(gf)(x) = f(g⁻¹x)`. -/
def onFunctions (Y : Type*) (g : G) (f : X → Y) : X → Y := fun x => f (g⁻¹ • x)

lemma subsets : IsLeftAction (onSubsets : G → Set X → Set X) := by
  constructor
  · intro S
    ext y
    simp [onSubsets]
  · intro g h S
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h • x, ⟨x, hx, rfl⟩, (mul_smul g h x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, mul_smul g h x⟩

/-- Atom: `grp.actions.induced-actions.proof-compose-the-induced-permutations`. -/
theorem induced_actions (G X : Type*) [Group G] [MulAction G X] :
    IsLeftAction (onSubsets : G → Set X → Set X) ∧
    (∀ (g : G) (S : Set X), (onSubsets g S).encard = S.encard) ∧
    (∀ k : ℕ, IsLeftAction (onKSubsets k : G → {S : Set X // S.encard = k} → _)) ∧
    (∀ k : ℕ, IsLeftAction (onTuples k : G → (Fin k → X) → _)) ∧
    (∀ Y : Type*, IsLeftAction (onFunctions Y : G → (X → Y) → _)) := by
  refine ⟨subsets, onSubsets_size, fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩
  · exact fun S => Subtype.ext (subsets.1 S.1)
  · exact fun g h S => Subtype.ext (subsets.2 g h S.1)
  · exact fun x => funext fun i => one_smul G (x i)
  · exact fun g h x => funext fun i => mul_smul g h (x i)
  · intro f
    funext x
    simp [onFunctions]
  · intro g h f
    funext x
    simp only [onFunctions]
    rw [mul_inv_rev, mul_smul]

end Arche.Lessons.Catalogue.Actions.InducedActions
