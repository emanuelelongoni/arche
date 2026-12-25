import Arche.Developments.NobodyInTheMiddle.Claim1

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim4

/-!
Certificate for the claim `m4` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the section
"What does 'below' mean?". A bag `(r, b)` holds `r` red and `b` blue sweets.
-/

open Arche.Lessons.First.W1Numbers.Least (least_element no_descent)
open Claim1 (StrongInduction LeastElement NoDescent noDescent_of_least strong_of_noDescent)

/-- A bag: the number of red sweets, then the number of blue ones. -/
abbrev Bag : Type := ℕ × ℕ

/-- One move: a blue sweet is eaten, or a red one is eaten and `k ≥ 0` blue ones are put in. -/
inductive Move : Bag → Bag → Prop
  | blue (r b : ℕ) : Move (r, b + 1) (r, b)
  | red (r b k : ℕ) : Move (r + 1, b) (r, b + k)

/-- `Game p n`: from the bag `p` there is a game with `n` moves that ends with the empty bag. -/
inductive Game : Bag → ℕ → Prop
  | empty : Game (0, 0) 0
  | move {p q : Bag} {n : ℕ} : Move p q → Game q n → Game p (n + 1)

/-- `Below q p`: the bag `q` lies below `p`; red first, then blue. -/
def Below (q p : Bag) : Prop := q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2

/-- Each move goes down. -/
theorem move_below {p q : Bag} (h : Move p q) : Below q p := by
  cases h with
  | blue r b => exact Or.inr ⟨rfl, Nat.lt_succ_self b⟩
  | red r b k => exact Or.inl (Nat.lt_succ_self r)

/-- No move is possible exactly from the empty bag. -/
theorem stuck_iff (p : Bag) : (¬ ∃ q, Move p q) ↔ p = (0, 0) := by
  constructor
  · obtain ⟨r, b⟩ := p
    intro h
    cases r with
    | succ r => exact absurd ⟨_, Move.red r b 0⟩ h
    | zero =>
      cases b with
      | succ b => exact absurd ⟨_, Move.blue 0 b⟩ h
      | zero => rfl
  · rintro rfl ⟨q, h⟩
    cases h

/-- The argument of the page: take the least number of red sweets that occurs; from then on only
blue ones are eaten. -/
theorem moves_end : ¬ ∃ s : ℕ → Bag, ∀ k, Move (s k) (s (k + 1)) := by
  rintro ⟨s, hs⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := least_element (Set.range fun k => (s k).1) ⟨_, 0, rfl⟩
  have down : ∀ k, (s (k + 1)).1 ≤ (s k).1 := fun k => by
    rcases move_below (hs k) with h | h <;> omega
  have const : ∀ j, (s (m + j)).1 = (s m).1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact le_antisymm ((down (m + j)).trans ih.le) (hm _ ⟨m + (j + 1), rfl⟩)
  refine no_descent ⟨fun j => (s (m + j)).2, fun j => ?_⟩
  rcases move_below (hs (m + j)) with h | h
  · have h1 := const j
    have h2 := const (j + 1)
    rw [← add_assoc] at h2
    omega
  · exact h.2

/-- Every sweet that is in the bag at the beginning needs a move. -/
theorem game_ge {p : Bag} {n : ℕ} (h : Game p n) : p.1 + p.2 ≤ n := by
  induction h with
  | empty => exact le_rfl
  | move hm _ ih => cases hm <;> simp only at ih ⊢ <;> omega

/-- If nothing is ever put in, the game has one move for each sweet. -/
theorem game_plain (r b : ℕ) : Game (r, b) (r + b) := by
  induction r with
  | zero =>
    induction b with
    | zero => exact Game.empty
    | succ b ih => exact Game.move (Move.blue 0 b) ih
  | succ r ih =>
    rw [Nat.add_right_comm]
    exact Game.move (Move.red r b 0) ih

/-- With a red sweet every number of moves from `r + b` on is possible, and no other. -/
theorem game_red_iff (r b n : ℕ) : Game (r + 1, b) n ↔ r + 1 + b ≤ n := by
  refine ⟨game_ge, fun h => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := Game.move (Move.red r b k) (game_plain r (b + k))
  rwa [show r + (b + k) + 1 = r + 1 + b + k by omega] at this

/-- Without red sweets the game has exactly `b` moves. -/
theorem game_blue_iff (b n : ℕ) : Game (0, b) n ↔ n = b := by
  refine ⟨fun h => ?_, ?_⟩
  · induction b generalizing n with
    | zero =>
      cases h with
      | empty => rfl
      | move hm _ => cases hm
    | succ b ih =>
      cases h with
      | move hm h' =>
        cases hm
        rw [ih _ h']
  · rintro rfl
    simpa using game_plain 0 n

/-- First the least number of red sweets, then the least number of blue ones among these. -/
theorem least_bag (A : Set Bag) (hA : A.Nonempty) : ∃ a ∈ A, ∀ b ∈ A, b = a ∨ Below a b := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨r, ⟨b₀, h₀⟩, hr⟩ := least_element {r | ∃ b, (r, b) ∈ A} ⟨p.1, p.2, hp⟩
  obtain ⟨b, hb, hmin⟩ := least_element {b | (r, b) ∈ A} ⟨b₀, h₀⟩
  refine ⟨(r, b), hb, ?_⟩
  rintro ⟨r', b'⟩ h'
  rcases Nat.lt_or_eq_of_le (hr r' ⟨b', h'⟩) with h | rfl
  · exact Or.inr (Or.inl h)
  · rcases Nat.lt_or_eq_of_le (hmin b' h') with h | rfl
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inl rfl

/-- Of two bags one of which lies below the other, only one does. -/
theorem below_asymm {p q : Bag} (h : Below p q) : ¬ Below q p := by
  unfold Below at *
  omega

/-- In every non-empty set there is a bag with no other of the set below it. -/
theorem least_below : LeastElement Below := by
  intro A hA
  obtain ⟨a, ha, h⟩ := least_bag A hA
  refine ⟨a, ha, fun b hb hba => ?_⟩
  rcases h b hb with rfl | hab
  · exact below_asymm hba hba
  · exact below_asymm hab hba

/-- The claim `m4`. -/
theorem certificate :
    -- the game goes on exactly as long as the bag is not empty, and there is no endless game
    (∀ p, (¬ ∃ q, Move p q) ↔ p = (0, 0)) ∧
    (¬ ∃ s : ℕ → Bag, ∀ k, Move (s k) (s (k + 1))) ∧
    -- with at least one red sweet there are games with at least `L` moves, for every `L`; more
    -- exactly, the possible numbers of moves are all those from `r + b` on
    (∀ r b, 1 ≤ r → ∀ L, ∃ n, L ≤ n ∧ Game (r, b) n) ∧
    (∀ r b, 1 ≤ r → ∀ n, Game (r, b) n ↔ r + b ≤ n) ∧
    -- without red sweets the game has exactly `b` moves
    (∀ b n, Game (0, b) n ↔ n = b) ∧
    -- each move goes to a bag that lies below
    (∀ p q, Move p q → Below q p) ∧
    -- infinitely many bags lie below `(3, 0)` and above `(2, 0)`, among them all `(2, b + 1)`
    (∀ b, Below (2, b + 1) (3, 0) ∧ Below (2, 0) (2, b + 1)) ∧
    {p | Below p (3, 0) ∧ Below (2, 0) p}.Infinite ∧
    -- nobody can go down for ever, and every non-empty set of bags has a least element
    (¬ ∃ s : ℕ → Bag, ∀ k, Below (s (k + 1)) (s k)) ∧
    (∀ A : Set Bag, A.Nonempty → ∃ a ∈ A, ∀ b ∈ A, b = a ∨ Below a b) ∧
    -- so strong induction works for bags
    (∀ P : Bag → Prop, (∀ p, (∀ q, Below q p → P q) → P p) → ∀ p, P p) := by
  have red : ∀ r b, 1 ≤ r → ∀ n, Game (r, b) n ↔ r + b ≤ n := by
    intro r b hr n
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact game_red_iff r b n
  have between : ∀ b, Below (2, b + 1) (3, 0) ∧ Below (2, 0) (2, b + 1) := fun b =>
    ⟨Or.inl (Nat.lt_succ_self 2), Or.inr ⟨rfl, Nat.succ_pos b⟩⟩
  refine ⟨stuck_iff, moves_end, fun r b hr L => ⟨L + (r + b), by omega, (red r b hr _).2 (by omega)⟩,
    red, game_blue_iff, fun _ _ => move_below, between, ?_, noDescent_of_least least_below,
    least_bag, strong_of_noDescent (noDescent_of_least least_below)⟩
  refine Set.infinite_of_injective_forall_mem (f := fun b : ℕ => ((2, b + 1) : Bag)) ?_ between
  intro b c h
  simpa using h

end Arche.Developments.NobodyInTheMiddle.Claim4
