import Mathlib.Algebra.Group.End
import Mathlib.Tactic

/-! # The two forms of an action agree

Form 1 is a map `a : G → X → X` with the laws (A1) and (A2); form 2 is a homomorphism from `G` to
the group of permutations of `X`. -/

namespace Arche.Lessons.Catalogue.Actions.TwoFormsOfAnAction

variable {G X : Type*} [Group G]

/-- The laws (A1) and (A2) for a map `(g, x) ↦ a g x`. -/
structure IsAction (a : G → X → X) : Prop where
  one : ∀ x, a 1 x = x
  mul : ∀ g h x, a (g * h) x = a g (a h x)

/-- The map of `g⁻¹` undoes the map of `g`. -/
lemma undo {a : G → X → X} (ha : IsAction a) (g : G) (x : X) : a g (a g⁻¹ x) = x := by
  rw [← ha.mul, mul_inv_cancel, ha.one]

lemma undo' {a : G → X → X} (ha : IsAction a) (g : G) (x : X) : a g⁻¹ (a g x) = x := by
  simpa using undo ha g⁻¹ x

/-- From form 1 to form 2. -/
def toHom (a : G → X → X) (ha : IsAction a) : G →* Equiv.Perm X where
  toFun g := ⟨a g, a g⁻¹, undo' ha g, undo ha g⟩
  map_one' := Equiv.ext ha.one
  map_mul' g h := Equiv.ext (ha.mul g h)

/-- From form 2 to form 1. -/
def toMap (ρ : G →* Equiv.Perm X) : G → X → X := fun g x => ρ g x

lemma toMap_isAction (ρ : G →* Equiv.Perm X) : IsAction (toMap ρ) where
  one x := by simp [toMap]
  mul g h x := by simp [toMap]

/-- The two forms of an action agree.
Atom: `grp.actions.two-forms-agree.proof-inverse-element-gives-inverse-map`. -/
theorem certificate :
    -- 1. an action in form 1 gives bijections, with the stated inverses, and a homomorphism
    (∀ (a : G → X → X) (ha : IsAction a),
      (∀ g, Function.Bijective (a g) ∧ Function.LeftInverse (a g⁻¹) (a g) ∧
        Function.RightInverse (a g⁻¹) (a g)) ∧
      ∀ g x, toHom a ha g x = a g x) ∧
    -- 2. a homomorphism gives an action in form 1
    (∀ ρ : G →* Equiv.Perm X, IsAction (toMap ρ) ∧ ∀ g x, toMap ρ g x = ρ g x) ∧
    -- 3. the two passages are inverse to each other
    (∀ (a : G → X → X) (ha : IsAction a), toMap (toHom a ha) = a) ∧
    ∀ ρ : G →* Equiv.Perm X, toHom (toMap ρ) (toMap_isAction ρ) = ρ := by
  refine ⟨fun a ha => ⟨fun g => ⟨?_, undo' ha g, undo ha g⟩, fun g x => rfl⟩,
    fun ρ => ⟨toMap_isAction ρ, fun g x => rfl⟩, fun a ha => rfl, fun ρ => ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨a g⁻¹, undo' ha g, undo ha g⟩
  · ext g x
    rfl

end Arche.Lessons.Catalogue.Actions.TwoFormsOfAnAction
