import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Submonoid.MulAction
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Claim3
open MulAction

/-!
Certificate for the claim `m3` of `dev.grp.actions.burnside.counting-orbits`, stated in the
section "What did we use?".

On three points `p, q, r` take the identity, the map `toQ` that sends every point to `q`, and the
map `toR` that sends every point to `r`. They form a submonoid `maps` of the monoid `Function.End
Point` of all maps from the three points to themselves, and act on the points by evaluation.
Mathlib's `MulAction.orbit` is defined for monoids: `orbit maps x` is the set of the points `m x`
with `m` in `maps`, that is, of the points that can be reached from `x`.
-/

/-- The three points. -/
inductive Point
  | p | q | r
  deriving DecidableEq, Fintype

open Point

/-- The map that sends every point to `q`. -/
def toQ : Function.End Point := fun _ => q

/-- The map that sends every point to `r`. -/
def toR : Function.End Point := fun _ => r

/-- The identity and the two constant maps, closed under composition. -/
def maps : Submonoid (Function.End Point) where
  carrier := {1, toQ, toR}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
      Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr (Or.inr rfl),
      Or.inr (Or.inr rfl)]

theorem one_ne_toQ : (1 : Function.End Point) ≠ toQ := fun h => nomatch congrFun h p

theorem one_ne_toR : (1 : Function.End Point) ≠ toR := fun h => nomatch congrFun h p

theorem toQ_ne_toR : toQ ≠ toR := fun h => nomatch congrFun h p

theorem card_maps : Nat.card maps = 3 := by
  change Nat.card ({1, toQ, toR} : Set (Function.End Point)) = 3
  rw [Nat.card_coe_set_eq, Set.ncard_eq_three]
  exact ⟨1, toQ, toR, one_ne_toQ, one_ne_toR, toQ_ne_toR, rfl⟩

theorem fixed_one : fixedBy Point (1 : Function.End Point) = Set.univ :=
  fixedBy_one_eq_univ Point _

theorem fixed_toQ : fixedBy Point toQ = {q} := Set.ext fun _ => eq_comm

theorem fixed_toR : fixedBy Point toR = {r} := Set.ext fun _ => eq_comm

theorem card_fixed_one : Nat.card (fixedBy Point (1 : Function.End Point)) = 3 := by
  rw [fixed_one, Nat.card_univ, Nat.card_eq_fintype_card]
  rfl

theorem card_fixed_toQ : Nat.card (fixedBy Point toQ) = 1 := by
  rw [fixed_toQ, Nat.card_unique]

theorem card_fixed_toR : Nat.card (fixedBy Point toR) = 1 := by
  rw [fixed_toR, Nat.card_unique]

/-- From `x` one reaches `x`, `q` and `r`. -/
theorem reached (x : Point) : orbit maps x = {x, q, r} := by
  ext y
  constructor
  · rintro ⟨⟨m, rfl | rfl | rfl⟩, rfl⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨1, rfl⟩, ⟨⟨toQ, Or.inr (Or.inl rfl)⟩, rfl⟩, ⟨⟨toR, Or.inr (Or.inr rfl)⟩, rfl⟩]

theorem reached_p : orbit maps p = Set.univ := by
  rw [reached]
  ext y
  cases y <;> simp

theorem reached_q : orbit maps q = {q, r} := by
  rw [reached, Set.insert_eq_of_mem (Set.mem_insert q {r})]

theorem reached_ne : orbit maps p ≠ orbit maps q := by
  rw [reached_p, reached_q]
  intro h
  have : p ∈ ({q, r} : Set Point) := h ▸ Set.mem_univ p
  simp at this

/-- The claim `m3`. -/
theorem certificate :
    -- the three maps: they are different, and closed under composition
    ((∀ x, (1 : Function.End Point) x = x) ∧ (∀ x, toQ x = q) ∧ (∀ x, toR x = r) ∧
      (maps : Set (Function.End Point)) = {1, toQ, toR} ∧ Nat.card maps = 3) ∧
    -- the points that they leave alone
    (Nat.card (fixedBy Point (1 : Function.End Point)) = 3 ∧
      Nat.card (fixedBy Point toQ) = 1 ∧
      Nat.card (fixedBy Point toR) = 1 ∧
      Nat.card (fixedBy Point (1 : Function.End Point)) + Nat.card (fixedBy Point toQ) +
        Nat.card (fixedBy Point toR) = 5 ∧
      ¬ Nat.card maps ∣ 5) ∧
    -- the points that they reach
    ((∀ x y, y ∈ orbit maps x ↔ ∃ m ∈ maps, m x = y) ∧
      orbit maps p = Set.univ ∧
      orbit maps q = {q, r}) ∧
    -- the two sets are different and meet
    orbit maps p ≠ orbit maps q ∧
    (orbit maps p ∩ orbit maps q).Nonempty := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, card_maps⟩,
    ⟨card_fixed_one, card_fixed_toQ, card_fixed_toR, ?_, ?_⟩,
    ⟨fun x y => ?_, reached_p, reached_q⟩, reached_ne, ⟨q, ?_⟩⟩
  · rw [card_fixed_one, card_fixed_toQ, card_fixed_toR]
  · rw [card_maps]
    decide
  · exact ⟨fun ⟨m, h⟩ => ⟨m, m.property, h⟩, fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩⟩
  · rw [reached_p, reached_q]
    exact ⟨Set.mem_univ q, Or.inl rfl⟩

end Arche.Developments.BurnsideCountingOrbits.Claim3
