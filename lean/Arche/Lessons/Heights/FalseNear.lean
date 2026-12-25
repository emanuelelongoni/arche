import Arche.Lessons.Heights.Loops
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Four flights of stairs, all of them up

The witness `comb.heights.false-near.witness`. The vertices `1, 2, 3, 4` of the text are
`0, 1, 2, 3` here, and neighbours are vertices that differ by `1` modulo `4`.
-/

namespace Arche.Lessons.Heights.FalseNear

open Arche.Lessons.Heights.Basic SimpleGraph

section General

variable {V : Type*} {A : Type*} [AddCommGroup A]

/-- `h` are heights near `x`: they have the differences `d` on all edges between vertices that are
`x` or neighbours of `x`. -/
def Near (G : SimpleGraph V) (d : V → V → A) (x : V) (h : V → A) : Prop :=
  ∀ a b, (a = x ∨ G.Adj x a) → (b = x ∨ G.Adj x b) → G.Adj a b → d a b = h b - h a

/-- The claim `comb.heights.false-near`, for all graphs with vertices in `V` and values in `A`. -/
def Claim (V : Type*) [Finite V] (A : Type*) [AddCommGroup A] : Prop :=
  ∀ (G : SimpleGraph V) (d : V → V → A), G.Connected → IsDiff G d →
    (∀ x, ∃ h : V → A, Near G d x h) → FromHeights G d

/-- What is true: on a graph without cycles, so on a tree, all differences come from heights. -/
theorem acyclic {G : SimpleGraph V} (hG : G.IsAcyclic) {d : V → V → A} (hd : IsDiff G d) :
    FromHeights G d :=
  (Loops.fromHeights_iff_cycles hd).2 fun _ p hp => (hG p hp).elim

/-- Heights near `x` can be changed by a constant so that they agree with heights near a neighbour
`y` at the two vertices `x` and `y`. -/
theorem glue {G : SimpleGraph V} {d : V → V → A} {x y : V} (e : G.Adj x y) {h h' : V → A}
    (H : Near G d x h) (H' : Near G d y h') :
    ∃ c, Near G d x (fun z => h z + c) ∧ h x + c = h' x ∧ h y + c = h' y := by
  refine ⟨h' x - h x, fun a b ha hb hab => ?_, by abel, ?_⟩
  · rw [H a b ha hb hab, add_sub_add_right_eq_sub]
  · have h1 := H x y (.inl rfl) (.inr e) e
    have h2 := H' x y (.inr e.symm) (.inl rfl) e
    rw [h1] at h2
    rw [add_sub_left_comm, h2]; abel

end General

/-- The tower: a cycle with four vertices. -/
def tower : SimpleGraph (Fin 4) where
  Adj x y := y = x + 1 ∨ x = y + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel tower.Adj := fun x y => inferInstanceAs (Decidable (y = x + 1 ∨ x = y + 1))

/-- The edges are `12, 23, 34, 41`. -/
theorem edges : tower.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by decide

/-- Every flight goes up by `4`, with `-4` for the way back. -/
def stairs (x y : Fin 4) : ℤ := if y = x + 1 then 4 else -4

theorem stairs_isDiff : IsDiff tower stairs := by unfold IsDiff; decide

theorem tower_connected : tower.Connected := by
  have h1 : tower.Reachable 0 1 := Adj.reachable (by decide)
  have h2 : tower.Reachable 1 2 := Adj.reachable (by decide)
  have h3 : tower.Reachable 2 3 := Adj.reachable (by decide)
  have h : ∀ x, tower.Reachable 0 x := by
    intro x
    fin_cases x
    exacts [.refl _, h1, h1.trans h2, (h1.trans h2).trans h3]
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-- The two neighbours of a vertex are not neighbours of each other. -/
theorem neighbours (x : Fin 4) :
    (∀ y, tower.Adj x y ↔ y = x - 1 ∨ y = x + 1) ∧ ¬ tower.Adj (x - 1) (x + 1) := by
  revert x; decide

/-- The heights `0, 4, 8` for `1, 2, 3` have the given differences near the vertex `2`. -/
theorem near_two : Near tower stairs 1 ![0, 4, 8, 0] := by unfold Near; decide

/-- In the same way there are heights near every vertex `x`: `0, 4, 8` for `x - 1, x, x + 1`. -/
theorem near_all (x : Fin 4) :
    Near tower stairs x fun z => if z = x - 1 then 0 else if z = x then 4 else 8 := by
  unfold Near; revert x; decide

/-- The round trip `1, 2, 3, 4, 1`. -/
def round : tower.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 0) (by decide) .nil)))

/-- Its sum is `16`. -/
theorem round_sum : sum stairs round = 16 := by decide

/-- So the differences do not come from heights. -/
theorem not_fromHeights : ¬ FromHeights tower stairs := fun H => by
  have := Loops.closed H round
  rw [round_sum] at this
  exact absurd this (by decide)

/-- `comb.heights.false-near.witness`: the tower is connected, there are heights near every vertex,
and yet the differences do not come from heights. -/
theorem witness : tower.Connected ∧ IsDiff tower stairs ∧
    (∀ x, ∃ h : Fin 4 → ℤ, Near tower stairs x h) ∧ sum stairs round = 16 ∧
    ¬ FromHeights tower stairs :=
  ⟨tower_connected, stairs_isDiff, fun x => ⟨_, near_all x⟩, round_sum, not_fromHeights⟩

/-- The claim is false. -/
theorem claim_false : ¬ Claim (Fin 4) ℤ := fun H =>
  not_fromHeights (H tower stairs tower_connected stairs_isDiff fun x => ⟨_, near_all x⟩)

/-- Where the hope breaks: take heights near `1`, near `2`, near `3`, near `4` and again near `1`,
each of which agree with the ones before at the two vertices in question. After one round the
heights near `1` are higher by `16`. -/
theorem higher (h₁ h₂ h₃ h₄ h₅ : Fin 4 → ℤ)
    (n₁ : Near tower stairs 0 h₁) (n₂ : Near tower stairs 1 h₂) (n₃ : Near tower stairs 2 h₃)
    (n₄ : Near tower stairs 3 h₄) (n₅ : Near tower stairs 0 h₅)
    (a₁ : h₁ 0 = h₂ 0 ∧ h₁ 1 = h₂ 1) (a₂ : h₂ 1 = h₃ 1 ∧ h₂ 2 = h₃ 2)
    (a₃ : h₃ 2 = h₄ 2 ∧ h₃ 3 = h₄ 3) (a₄ : h₄ 3 = h₅ 3 ∧ h₄ 0 = h₅ 0) :
    ∀ z, (z = 0 ∨ tower.Adj 0 z) → h₅ z = h₁ z + 16 := by
  have e₁ : (4 : ℤ) = h₁ 1 - h₁ 0 := n₁ 0 1 (by decide) (by decide) (by decide)
  have e₂ : (4 : ℤ) = h₂ 2 - h₂ 1 := n₂ 1 2 (by decide) (by decide) (by decide)
  have e₃ : (4 : ℤ) = h₃ 3 - h₃ 2 := n₃ 2 3 (by decide) (by decide) (by decide)
  have e₄ : (4 : ℤ) = h₄ 0 - h₄ 3 := n₄ 3 0 (by decide) (by decide) (by decide)
  have e₅ : (4 : ℤ) = h₅ 1 - h₅ 0 := n₅ 0 1 (by decide) (by decide) (by decide)
  have e₆ : (4 : ℤ) = h₁ 0 - h₁ 3 := n₁ 3 0 (by decide) (by decide) (by decide)
  have e₇ : (4 : ℤ) = h₅ 0 - h₅ 3 := n₅ 3 0 (by decide) (by decide) (by decide)
  intro z hz
  fin_cases z
  · change h₅ 0 = h₁ 0 + 16; omega
  · change h₅ 1 = h₁ 1 + 16; omega
  · exact absurd hz (by decide)
  · change h₅ 3 = h₁ 3 + 16; omega

end Arche.Lessons.Heights.FalseNear
