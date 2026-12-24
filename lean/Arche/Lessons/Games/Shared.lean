import Arche.Lessons.Games.OpenGames

/-! Games of infinite length with rules. Two players move in turn; the player `0` makes the moves
number `0, 2, 4, …` and the player `1` the moves number `1, 3, 5, …`. -/

namespace Arche.Lessons.Games.Shared
open OpenGames

variable {M : Type*}

/-- `R n x` says that the `n`-th move of `x` is allowed after the moves before it. -/
abbrev Rule (M : Type*) := ℕ → Play M → Prop

/-- `s` is a winning strategy of the player `p` in the game with the rule `R`, where the player `p`
has to reach a play in `good`: in each position that arises by allowed moves and in which `p` has
played by `s`, the answer of `s` is allowed, and each infinite play by the rule in which `p` plays
by `s` lies in `good`. -/
structure Winning (R : Rule M) (p : ℕ) (good : Set (Play M)) (s : Strategy M) : Prop where
  legal : ∀ (x : Play M) (n : ℕ), n%2 = p → (∀ k < n, R k x) →
    (∀ k ≤ n, k%2 = p → x k = s k (hist x k)) → R n x
  wins : ∀ x : Play M, (∀ n, R n x) → follows s p 0 x → x ∈ good

/-- Two strategies, one for each player, give a play. -/
lemma versus (s t : Strategy M) : ∃ x : Play M, follows s 0 0 x ∧ follows t 1 0 x := by
  let x : Play M := Nat.lt_wfRel.wf.fix fun n rec =>
    if n%2 = 0 then s n (fun i => rec i.val i.isLt) else t n (fun i => rec i.val i.isLt)
  have eq (n : ℕ) : x n = if n%2 = 0 then s n (hist x n) else t n (hist x n) :=
    WellFounded.fix_eq _ _ _
  exact ⟨x,fun n _ h => by rw [eq,ite_eq_left h],fun n _ h => by rw [eq,ite_eq_right (by omega)]⟩

/-- The two players do not both have a winning strategy. -/
lemma not_both {R : Rule M} {P Q : Set (Play M)} {s t : Strategy M} (hs : Winning R 0 P s)
    (ht : Winning R 1 Q t) : ∃ x, (∀ n, R n x) ∧ x ∈ P ∧ x ∈ Q := by
  obtain ⟨x,f,g⟩ := versus s t
  have ok (n : ℕ) : R n x := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · exact hs.legal x n h ih fun k _ => f k (Nat.zero_le _)
      · exact ht.legal x n h ih fun k _ => g k (Nat.zero_le _)
  exact ⟨x,ok,hs.wins x ok f,ht.wins x ok g⟩

/-- A position as a play, with `d` for the missing moves. -/
def fill (d : M) {n : ℕ} (u : Fin n → M) : Play M := fun i => if h : i < n then u ⟨i,h⟩ else d

lemma fill_hist (d : M) (x : Play M) {n i : ℕ} (h : i < n) : fill d (hist x n) i = x i := by
  simp [fill,h,hist]

end Arche.Lessons.Games.Shared
