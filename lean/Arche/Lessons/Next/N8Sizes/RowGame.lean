import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! `x.set.match.row-game`: Anna writes rows of signs, Ben writes one sign in each round.

`R` indexes Anna's rows and `P` the places of a row. The functions `r` and `p` give the round in
which a row or a sign of Ben is written; in a round Anna writes first. For the finite game
`R = Fin k` and `P = Fin m`, for the endless game both are `ℕ`. Rounds are counted from `0`. -/

namespace Arche.Lessons.Next.N8Sizes.RowGame

variable {R P : Type} (r : R → ℕ) (p : P → ℕ)

/-- Anna's strategy: her row `j` is a function of the signs that Ben has written in earlier
rounds. -/
abbrev AnnaStrategy := (j : R) → ({i : P // p i < r j} → Bool) → P → Bool

/-- Ben's strategy: his sign `i` is a function of the rows that Anna has written up to that
round, the row of the same round included. -/
abbrev BenStrategy := (i : P) → ({j : R // r j ≤ p i} → P → Bool) → Bool

/-- The table that Anna's strategy writes if Ben's signs are `b`. -/
def annaTable (α : AnnaStrategy r p) (b : P → Bool) : R → P → Bool :=
  fun j => α j fun i => b i.1

/-- The row that Ben's strategy writes if Anna's table is `t`. -/
def benRow (β : BenStrategy r p) (t : R → P → Bool) : P → Bool :=
  fun i => β i fun j => t j.1

/-- Anna can force a win: whatever signs Ben writes, his row is one of her rows. -/
def AnnaForces : Prop := ∃ α : AnnaStrategy r p, ∀ b, ∃ j, annaTable r p α b j = b

/-- Ben can force a win: whatever rows Anna writes, his row is none of them. -/
def BenForces : Prop := ∃ β : BenStrategy r p, ∀ t, ∀ j, t j ≠ benRow r p β t

/-- Ben's signs in the play of two strategies against each other. -/
def play (α : AnnaStrategy r p) (β : BenStrategy r p) (i : P) : Bool :=
  β i fun j => α j.1 fun i' => play α β i'.1
termination_by p i
decreasing_by exact lt_of_lt_of_le i'.2 j.2

/-- Two strategies can be played against each other, so not both players can force a win. -/
lemma not_both : ¬ (AnnaForces r p ∧ BenForces r p) := by
  rintro ⟨⟨α, hα⟩, β, hβ⟩
  obtain ⟨j, hj⟩ := hα (play r p α β)
  refine hβ (annaTable r p α (play r p α β)) j (hj.trans ?_)
  funext i
  rw [play]
  rfl

/-- Steps 1 and 3. If each row `j` has a place of the same round, Ben writes there the sign that
is not in Anna's row, and he wins. His other signs do not matter; he writes `0`. -/
lemma ben_forces (hr : Function.Injective r) (h : ∀ j, ∃ i, p i = r j) : BenForces r p := by
  classical
  refine ⟨fun i seen => if hj : ∃ j, r j = p i then !(seen ⟨hj.choose, hj.choose_spec.le⟩ i)
    else false, fun t j e => ?_⟩
  obtain ⟨i, hi⟩ := h j
  have hj : ∃ j, r j = p i := ⟨j, hi.symm⟩
  have hc : hj.choose = j := hr (hj.choose_spec.trans hi)
  have := congrFun e i
  simp only [benRow, dite_eq_left hj, hc] at this
  simp at this

/-- Step 1. If a row comes after all signs of Ben, Anna copies his row there. -/
lemma anna_forces (j : R) (h : ∀ i, p i < r j) : AnnaForces r p := by
  classical
  refine ⟨fun j' seen i => if hi : p i < r j' then seen ⟨i, hi⟩ else false, fun b => ⟨j, ?_⟩⟩
  funext i
  simp [annaTable, h i]

/-- The game of (a), with `k` rows of `m` signs. -/
abbrev AnnaForcesA (k m : ℕ) : Prop := AnnaForces (Fin.val : Fin k → ℕ) (Fin.val : Fin m → ℕ)
/-- The game of (a), with `k` rows of `m` signs. -/
abbrev BenForcesA (k m : ℕ) : Prop := BenForces (Fin.val : Fin k → ℕ) (Fin.val : Fin m → ℕ)

/-- The game of (b): Ben sees the whole table before he writes. Anna's strategy is a table. -/
def AnnaForcesB (k m : ℕ) : Prop := ∃ t : Fin k → Fin m → Bool, ∀ b, ∃ j, t j = b
/-- The game of (b): Ben's strategy is a function of the whole table. -/
def BenForcesB (k m : ℕ) : Prop :=
  ∃ β : (Fin k → Fin m → Bool) → Fin m → Bool, ∀ t, ∀ j, t j ≠ β t

/-- Step 1. -/
lemma part_a (k m : ℕ) : (BenForcesA k m ↔ k ≤ m) ∧ (AnnaForcesA k m ↔ m < k) := by
  have ben : k ≤ m → BenForcesA k m := fun h =>
    ben_forces _ _ Fin.val_injective fun j => ⟨⟨j, j.2.trans_le h⟩, rfl⟩
  have anna : m < k → AnnaForcesA k m := fun h => anna_forces _ _ ⟨m, h⟩ fun i => i.2
  refine ⟨⟨fun h => ?_, ben⟩, ⟨fun h => ?_, anna⟩⟩
  · by_contra hk
    exact not_both _ _ ⟨anna (not_le.mp hk), h⟩
  · by_contra hk
    exact not_both _ _ ⟨h, ben (not_lt.mp hk)⟩

/-- Step 2. There are `2 ^ m` rows, so a table with fewer rows misses one. -/
lemma ben_b {k m : ℕ} (h : k < 2 ^ m) : BenForcesB k m := by
  have miss : ∀ t : Fin k → Fin m → Bool, ∃ b, ∀ j, t j ≠ b := by
    intro t
    by_contra hc
    push Not at hc
    have := Fintype.card_le_of_surjective t hc
    simp at this
    omega
  choose β hβ using miss
  exact ⟨β, hβ⟩

/-- Step 2. With at least `2 ^ m` rows Anna writes down all of them. -/
lemma anna_b {k m : ℕ} (h : 2 ^ m ≤ k) : AnnaForcesB k m := by
  obtain ⟨f⟩ : Nonempty ((Fin m → Bool) ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- Step 2. -/
lemma part_b (k m : ℕ) : (BenForcesB k m ↔ k < 2 ^ m) ∧ (AnnaForcesB k m ↔ 2 ^ m ≤ k) := by
  have no : ¬ (AnnaForcesB k m ∧ BenForcesB k m) := by
    rintro ⟨⟨t, ht⟩, β, hβ⟩
    obtain ⟨j, hj⟩ := ht (β t)
    exact hβ t j hj
  refine ⟨⟨fun h => ?_, ben_b⟩, ⟨fun h => ?_, anna_b⟩⟩
  · by_contra hk
    exact no ⟨anna_b (not_lt.mp hk), h⟩
  · by_contra hk
    exact no ⟨h, ben_b (not_le.mp hk)⟩

/-- `x.set.match.row-game.solution`. (a) Ben can force a win exactly if `k ≤ m`, and Anna exactly
if `k > m`. (b) If Ben sees the table first, he can force a win exactly if `k < 2 ^ m`, and
otherwise Anna can. (c) In the endless game Ben can force a win, and Anna cannot. -/
theorem row_game :
    (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      ((BenForcesA k m ↔ k ≤ m) ∧ (AnnaForcesA k m ↔ m < k)) ∧
      ((BenForcesB k m ↔ k < 2 ^ m) ∧ (AnnaForcesB k m ↔ 2 ^ m ≤ k))) ∧
    (BenForces (id : ℕ → ℕ) (id : ℕ → ℕ) ∧ ¬ AnnaForces (id : ℕ → ℕ) (id : ℕ → ℕ)) := by
  refine ⟨fun k m _ _ => ⟨part_a k m, part_b k m⟩, ?_⟩
  have ben : BenForces (id : ℕ → ℕ) (id : ℕ → ℕ) :=
    ben_forces _ _ Function.injective_id fun j => ⟨j, rfl⟩
  exact ⟨ben, fun h => not_both _ _ ⟨h, ben⟩⟩

end Arche.Lessons.Next.N8Sizes.RowGame
