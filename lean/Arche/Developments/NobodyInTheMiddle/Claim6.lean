import Arche.Developments.NobodyInTheMiddle.Claim4

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim6

/-!
Certificate for the claim `m6` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the problem
"Twenty-one matches". Two players move in turn, and whoever makes the last move wins.
-/

open Arche.Lessons.First.W1Numbers.Least (strong_induction)
open Claim4 (Bag Move)

/-- `Wins move x`: the player who has the turn at `x` can force a win in finitely many moves. They
have a move to some `y` such that they can force a win again after every answer of the other
player. If there is no answer, their move was the last one and they have won. -/
inductive Wins {X : Type*} (move : X → X → Prop) : X → Prop
  | intro {x y : X} : move x y → (∀ z, move y z → Wins move z) → Wins move x

section
variable {X : Type*} {move : X → X → Prop}

/-- If the other player can force a win after every move, then the player who has the turn cannot:
not both players can force a win. -/
theorem not_wins {x : X} (h : ∀ y, move x y → Wins move y) : ¬ Wins move x := by
  intro hx
  induction hx with
  | intro hxy _ ih =>
    cases h _ hxy with
    | intro hyz hz => exact ih _ hyz hz

end

/-- One move in the game with matches: 1, 2 or 3 are taken, and `m` are left. -/
def Take (n m : ℕ) : Prop := ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ n = m + k

/-- Strong induction on the number of matches: who can force a win. -/
theorem matches_both : ∀ n, (¬ 4 ∣ n → Wins Take n) ∧ (4 ∣ n → ∀ m, Take n m → Wins Take m) := by
  refine strong_induction _ fun n ih => ⟨fun h => ?_, ?_⟩
  · have e : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    exact Wins.intro (y := 4 * (n / 4)) ⟨n % 4, by omega, by omega, e⟩
      ((ih (4 * (n / 4)) (by omega)).2 ⟨_, rfl⟩)
  · rintro h m ⟨k, h1, h3, rfl⟩
    exact (ih m (by omega)).1 (by omega)

theorem matches_iff (n : ℕ) : Wins Take n ↔ ¬ 4 ∣ n :=
  ⟨fun h h4 => not_wins ((matches_both n).2 h4) h, (matches_both n).1⟩

/-- With blue sweets only, the players have no choice. -/
theorem blue_both (b : ℕ) : (b % 2 = 1 → Wins Move (0, b)) ∧
    (b % 2 = 0 → ∀ q, Move (0, b) q → Wins Move q) := by
  induction b with
  | zero => exact ⟨fun h => by omega, fun _ q hq => by cases hq⟩
  | succ b ih =>
    refine ⟨fun h => Wins.intro (Move.blue 0 b) (ih.2 (by omega)), fun h q hq => ?_⟩
    cases hq
    exact ih.1 (by omega)

theorem blue_iff (b : ℕ) : Wins Move (0, b) ↔ Odd b := by
  rw [Nat.odd_iff]
  refine ⟨fun h => ?_, (blue_both b).1⟩
  by_contra h'
  exact not_wins ((blue_both b).2 (by omega)) h

/-- The claim `m6`. -/
theorem certificate :
    -- the player to move can force a win exactly if 4 does not divide `n`
    (∀ n, Wins Take n ↔ ¬ 4 ∣ n) ∧
    -- otherwise the other player can, whatever the first move is
    (∀ n, 4 ∣ n → ∀ m, Take n m → Wins Take m) ∧
    -- with 21 matches the player to move wins; taking 1 leaves 20, from where the other player
    -- cannot force a win, and it is the only such first move
    Wins Take 21 ∧ Take 21 20 ∧ (∀ m, Take 20 m → Wins Take m) ∧ ¬ Wins Take 20 ∧
    (∀ m, Take 21 m → ¬ Wins Take m → m = 20) ∧
    -- the sweets: without red ones the player to move wins exactly if the number of blue is odd
    (∀ b, Wins Move (0, b) ↔ Odd b) ∧
    (∀ b, Even b → ∀ q, Move (0, b) q → Wins Move q) ∧
    -- with one red sweet the player to move wins: they eat it and put in none or one blue sweet, so
    -- that the number of blue ones is even
    (∀ b, Wins Move (1, b)) ∧
    (∀ b, ∃ k ≤ 1, Even (b + k) ∧ Move (1, b) (0, b + k) ∧
      ∀ q, Move (0, b + k) q → Wins Move q) := by
  have red : ∀ b, ∃ k ≤ 1, Even (b + k) ∧ Move (1, b) (0, b + k) ∧
      ∀ q, Move (0, b + k) q → Wins Move q := by
    intro b
    have h : (b + b % 2) % 2 = 0 := by omega
    exact ⟨b % 2, by omega, Nat.even_iff.2 h, Move.red 0 b _, (blue_both _).2 h⟩
  refine ⟨matches_iff, fun n => (matches_both n).2, (matches_iff 21).2 (by decide),
    ⟨1, by decide, by decide, rfl⟩, (matches_both 20).2 (by decide),
    fun h => (matches_iff 20).1 h (by decide), ?_, blue_iff,
    fun b hb => (blue_both b).2 (Nat.even_iff.1 hb), fun b => ?_, red⟩
  · rintro m ⟨k, h1, h3, e⟩ h
    rw [matches_iff, not_not] at h
    omega
  · obtain ⟨k, -, -, hm, h⟩ := red b
    exact Wins.intro hm h

end Arche.Developments.NobodyInTheMiddle.Claim6
