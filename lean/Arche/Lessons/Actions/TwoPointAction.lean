import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.ZMod.Defs
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

/-! The two readings of a switch. See the draft route `two-point-action`. -/

open CategoryTheory

namespace Arche.TwoPointAction

/-- Use a group element as a labelled loop at the single object. -/
def arrow {G : Type*} [Group G] (g : G) : SingleObj.star G ⟶ SingleObj.star G := g

/-- Each arrow acts by the corresponding permutation. In diagram order
`h ≫ g` applies `h` first, hence has label `g * h`. No commutativity is used. -/
theorem translation {G X : Type*} [Group G] [MulAction G X] (g h : G) (x : X) :
    (actionAsFunctor G X).map (arrow g) x = MulAction.toPermHom G X g x ∧
    (actionAsFunctor G X).map (𝟙 (SingleObj.star G)) x = x ∧
    (actionAsFunctor G X).map (arrow h ≫ arrow g) x =
      MulAction.toPermHom G X g (MulAction.toPermHom G X h x) := by
  -- Read an arrow on a point (TauCeti), then use the definition of the permutation.
  have read (k : G) : (actionAsFunctor G X).map (arrow k) x = k • x :=
    actionAsFunctor_map_apply G X (a := SingleObj.star G) (b := SingleObj.star G) k x
  refine ⟨read g, ?_, ?_⟩
  · rw [SingleObj.id_as_one]
    exact (read 1).trans (one_smul G x)
  · rw [SingleObj.comp_as_mul]
    exact (read (g * h)).trans (mul_smul g h x)

/-- Count presses modulo two. The additive zero (identity) also labels off. -/
abbrev Switch := Multiplicative (ZMod 2)

/-- The nonidentity instruction also labels on. -/
def press : Switch := Multiplicative.ofAdd 1

/-- Addition of parity classes realises the two-state toggle, both as a
permutation and as the image of the composite loop. -/
theorem toggle : (∀ x : Switch, x = 1 ∨ x = press) ∧ press ≠ 1 ∧ press * press = 1 ∧
    (∀ x : Switch, (1 : Switch) • x = x) ∧
    MulAction.toPermHom Switch Switch press 1 = press ∧
    MulAction.toPermHom Switch Switch press press = 1 ∧
    (∀ g h x : Switch, (g * h) • x = g • (h • x)) ∧
    (∀ x : Switch, (actionAsFunctor Switch Switch).map (arrow press ≫ arrow press) x = x) := by
  -- The labels are the two distinct residues. One plus one is zero modulo two.
  have states : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have distinct : press ≠ 1 := by decide
  have twice : press * press = 1 := rfl
  -- Adding zero does nothing. Adding one interchanges the states.
  have idle (x : Switch) : (1 : Switch) • x = x := one_mul x
  have off : MulAction.toPermHom Switch Switch press 1 = press := mul_one press
  have lit : MulAction.toPermHom Switch Switch press press = 1 := twice
  -- Combining instructions is associativity. Apply the translation, then combine the presses.
  have combine (g h x : Switch) : (g * h) • x = g • (h • x) := mul_assoc g h x
  refine ⟨states, distinct, twice, idle, off, lit, combine, fun x => ?_⟩
  have composite : (actionAsFunctor Switch Switch).map (arrow press ≫ arrow press) x =
      press • (press • x) := (translation press press x).2.2
  have twoPresses : (press * press) • x = x := by rw [twice, idle]
  exact composite.trans ((combine press press x).symm.trans twoPresses)

/-- The modified switch obeys the identity rule but a press always turns the lamp on. -/
def stuck (g x : Switch) : Switch := if g = 1 then x else press

/-- Test the composition rule at (press, press, off). -/
theorem stuckFails : (∀ x, stuck 1 x = x) ∧ (∀ x, stuck press x = press) ∧
    stuck (press * press) 1 = 1 ∧ stuck press (stuck press 1) = press ∧
    ¬ (∀ g h x, stuck (g * h) x = stuck g (stuck h x)) := by
  obtain ⟨_, distinct, twice, _⟩ := toggle
  have idle (x) : stuck 1 x = x := by simp [stuck]
  have lit (x) : stuck press x = press := by simp [stuck, distinct]
  have product : stuck (press * press) 1 = 1 := by rw [twice, idle]
  have successive : stuck press (stuck press 1) = press := lit _
  refine ⟨idle, lit, product, successive, fun law => distinct ?_⟩
  exact successive.symm.trans ((law press press 1).symm.trans product)

end Arche.TwoPointAction
