import Arche.Lessons.Actions.OrbitCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Claim2
open MulAction

/-!
Certificate for the claim `m2` of `dev.grp.actions.burnside.counting-orbits`, stated in the
section "Back to the square": the four rotations of a square act on the colourings of its corners
in three colours.

The corners are numbered `0, 1, 2, 3` in order around the square, by `ZMod 4`, so the corner
opposite to `i` is `i + 2`. The rotation through `k` quarter turns moves the colour at corner `i`
to corner `i + k`. The four rotations form the group `Multiplicative (ZMod 4)`.

As in the text, the fixed colourings are described first (constant for a quarter turn, equal at
opposite corners for the half turn), then counted, and the number of orbits is taken from the
average formula `Arche.OrbitCounting.countFirst`. The orbits are not enumerated.
-/

/-- The group of the four rotations. -/
abbrev Rotation := Multiplicative (ZMod 4)

/-- The rotation through `k` quarter turns. -/
abbrev turn (k : ZMod 4) : Rotation := Multiplicative.ofAdd k

/-- A colouring of the four corners in three colours. -/
abbrev Colouring := ZMod 4 → Fin 3

/-- The colour at corner `i` moves to corner `i + k`. -/
instance : MulAction Rotation Colouring where
  smul g c := fun i => c (i - g.toAdd)
  one_smul c := funext fun i => congrArg c (sub_zero i)
  mul_smul g h c := funext fun i => congrArg c (sub_add_eq_sub_sub i g.toAdd h.toAdd)

theorem turn_apply (k : ZMod 4) (c : Colouring) (i : ZMod 4) : (turn k • c) i = c (i - k) := rfl

/-- A colouring is left alone by the turn through `k` exactly if corners `k` apart agree. -/
theorem fixed_iff (k : ZMod 4) (c : Colouring) : turn k • c = c ↔ ∀ i, c i = c (i + k) := by
  constructor
  · intro h i
    have := congrFun h (i + k)
    rwa [turn_apply, add_sub_cancel_right] at this
  · intro h
    funext i
    rw [turn_apply, h (i - k), sub_add_cancel]

/-- The turn through one quarter leaves exactly the constant colourings alone. -/
theorem quarter_iff (c : Colouring) : turn 1 • c = c ↔ ∀ i j, c i = c j := by
  rw [fixed_iff]
  refine ⟨fun h => ?_, fun h i => h _ _⟩
  have h0 : c 0 = c 1 := h 0
  have h1 : c 1 = c 2 := h 1
  have h2 : c 2 = c 3 := h 2
  have all : ∀ i, c i = c 0 := by
    intro i
    fin_cases i
    exacts [rfl, h0.symm, (h0.trans h1).symm, (h0.trans (h1.trans h2)).symm]
  exact fun i j => (all i).trans (all j).symm

/-- The turn through three quarters undoes the turn through one, so it leaves the same alone. -/
theorem three_quarter_iff (c : Colouring) : turn 3 • c = c ↔ ∀ i j, c i = c j := by
  have inv : (turn 1)⁻¹ = turn 3 := by decide
  rw [← quarter_iff, ← inv, inv_smul_eq_iff, eq_comm]

/-- The half turn leaves a colouring alone exactly if opposite corners agree. -/
theorem half_iff (c : Colouring) : turn 2 • c = c ↔ ∀ i, c i = c (i + 2) :=
  fixed_iff 2 c

theorem card_colouring : Nat.card Colouring = 81 := by
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The turn through `0` leaves all colourings alone. -/
theorem fixed_zero : Nat.card (fixedBy Colouring (turn 0)) = 81 := by
  rw [show turn 0 = 1 from rfl, fixedBy_one_eq_univ, Nat.card_univ, card_colouring]

/-- A constant colouring is given by one colour. -/
def constantEquiv : {c : Colouring // ∀ i j, c i = c j} ≃ Fin 3 where
  toFun c := c.val 0
  invFun a := ⟨fun _ => a, fun _ _ => rfl⟩
  left_inv c := Subtype.ext (funext fun i => c.property 0 i)
  right_inv _ := rfl

/-- A colouring in which opposite corners agree is given by the colours of the corners `0`, `1`. -/
def oppositeEquiv : {c : Colouring // ∀ i, c i = c (i + 2)} ≃ Fin 3 × Fin 3 where
  toFun c := (c.val 0, c.val 1)
  invFun a := ⟨![a.1, a.2, a.1, a.2], by intro i; fin_cases i <;> rfl⟩
  left_inv c := by
    have h0 : c.val 0 = c.val 2 := c.property 0
    have h1 : c.val 1 = c.val 3 := c.property 1
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    exacts [rfl, rfl, h0, h1]
  right_inv _ := rfl

theorem fixed_one : Nat.card (fixedBy Colouring (turn 1)) = 3 :=
  (Nat.card_congr ((Equiv.subtypeEquivRight quarter_iff).trans constantEquiv)).trans
    (Nat.card_fin 3)

theorem fixed_three : Nat.card (fixedBy Colouring (turn 3)) = 3 :=
  (Nat.card_congr ((Equiv.subtypeEquivRight three_quarter_iff).trans constantEquiv)).trans
    (Nat.card_fin 3)

theorem fixed_two : Nat.card (fixedBy Colouring (turn 2)) = 3 * 3 :=
  (Nat.card_congr ((Equiv.subtypeEquivRight half_iff).trans oppositeEquiv)).trans (by
    rw [Nat.card_prod, Nat.card_fin])

theorem card_rotation : Nat.card Rotation = 4 :=
  Nat.card_zmod 4

/-- A sum over the four rotations, written out. -/
theorem sum_rotation (f : Rotation → ℚ) :
    ∑ g, f g = f (turn 0) + f (turn 1) + f (turn 2) + f (turn 3) :=
  Fin.sum_univ_four f

/-- The average `(81 + 3 + 9 + 3) / 4` is `24`. -/
theorem card_orbits : Nat.card (orbitRel.Quotient Rotation Colouring) = 24 := by
  have h := Arche.OrbitCounting.countFirst Rotation Colouring
  rw [sum_rotation, fixed_zero, fixed_one, fixed_two, fixed_three, card_rotation] at h
  norm_num at h
  exact_mod_cast h

/-- The claim `m2`. -/
theorem certificate :
    -- the action: four rotations, and the colour at corner `i - k` comes to corner `i`
    (Nat.card Rotation = 4 ∧
      ∀ (k : ZMod 4) (c : Colouring) (i : ZMod 4), (turn k • c) i = c (i - k)) ∧
    Nat.card Colouring = 81 ∧
    -- which colourings are left alone
    ((∀ c : Colouring, turn 1 • c = c ↔ ∀ i j, c i = c j) ∧
      (∀ c : Colouring, turn 2 • c = c ↔ ∀ i, c i = c (i + 2)) ∧
      (∀ c : Colouring, turn 3 • c = c ↔ ∀ i j, c i = c j)) ∧
    -- how many are left alone
    (Nat.card (fixedBy Colouring (turn 0)) = 81 ∧
      Nat.card (fixedBy Colouring (turn 1)) = 3 ∧
      Nat.card (fixedBy Colouring (turn 2)) = 9 ∧
      Nat.card (fixedBy Colouring (turn 3)) = 3) ∧
    -- the number of orbits
    Nat.card (orbitRel.Quotient Rotation Colouring) = 24 :=
  ⟨⟨card_rotation, turn_apply⟩, card_colouring, ⟨quarter_iff, half_iff, three_quarter_iff⟩,
    ⟨fixed_zero, fixed_one, fixed_two, fixed_three⟩, card_orbits⟩

end Arche.Developments.BurnsideCountingOrbits.Claim2
