import Arche.Lessons.First.W9Counting.Number

/-!
# The games of a knockout tournament

The games are numbered in the order in which they are played; games of one round may be numbered in
any order. The argument sends each game to its loser.
-/

namespace Arche.Lessons.First.W9Counting.Knockout

open Function Number

/-- A knockout tournament with the players `P` and the games `1, …, m` in the order of play.
A player who has lost a game has left. -/
structure Tournament (P : Type*) (m : ℕ) where
  /-- the winner of a game -/
  winner : Seg m → P
  /-- the loser of a game; there is no draw -/
  loser : Seg m → P
  /-- two different players play -/
  two : ∀ i, winner i ≠ loser i
  /-- the loser of an earlier game has left and does not win a later one -/
  winner_present : ∀ i j, j.1 < i.1 → loser j ≠ winner i
  /-- the loser of an earlier game has left and does not lose a later one -/
  loser_present : ∀ i j, j.1 < i.1 → loser j ≠ loser i
  /-- at the end exactly one player is left, that is, has lost no game -/
  one_left : ∃! p, ∀ i, loser i ≠ p

variable {P : Type*} {m : ℕ}

/-- The games are matched with the players other than the winner `w`: no two games have the same
loser, and every other player loses a game. -/
theorem loser_bijective (T : Tournament P m) (w : P) (hw : ∀ i, T.loser i ≠ w) :
    Bijective (fun i => (⟨T.loser i, hw i⟩ : ({w}ᶜ : Set P))) := by
  constructor
  · intro i j hij
    have h : T.loser i = T.loser j := congrArg Subtype.val hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (T.loser_present j i hlt h).elim
    · exact Subtype.ext heq
    · exact (T.loser_present i j hgt h.symm).elim
  · rintro ⟨p, hp⟩
    by_contra hno
    -- otherwise this player would still be there
    have hstill : ∀ i, T.loser i ≠ p := fun i hi => hno ⟨i, Subtype.ext hi⟩
    exact hp (T.one_left.unique hstill hw)

/-- Certifies `comb.tally.eg-knockout`, the general claim: with `n` players there are `n - 1`
games, whoever plays against whom and in whatever order. -/
theorem games {n : ℕ} (hP : HasCount P n) (T : Tournament P m) : 1 ≤ n ∧ m = n - 1 := by
  obtain ⟨w, hw, -⟩ := T.one_left
  have h1 : HasCount ({w}ᶜ : Set P) m := ⟨_, loser_bijective T w hw⟩
  have h2 := sum_rule h1 (hasCount_singleton w) (Set.compl_inter_self _)
  rw [Set.compl_union_self] at h2
  have h3 : HasCount P (m + 1) :=
    h2.map Subtype.val ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  have := count_unique hP h3
  omega

/-- The hypotheses can hold: for every `m` there is a tournament with `m + 1` players and `m` games,
in which player `m + 1` beats all others one after another. -/
theorem exists_tournament (m : ℕ) : Nonempty (Tournament (Seg (m + 1)) m) := by
  refine ⟨⟨fun _ => ⟨m + 1, by omega, le_rfl⟩, fun i => ⟨i.1, i.2.1, by have := i.2.2; omega⟩,
    fun i h => ?_, fun i j _ h => ?_, fun i j hij h => ?_, ⟨⟨m + 1, by omega, le_rfl⟩, ?_, ?_⟩⟩⟩
  · have h : m + 1 = i.1 := congrArg Subtype.val h
    have := i.2.2; omega
  · have h : j.1 = m + 1 := congrArg Subtype.val h
    have := j.2.2; omega
  · have h : j.1 = i.1 := Subtype.mk.inj h
    omega
  · intro i h
    have h : i.1 = m + 1 := congrArg Subtype.val h
    have := i.2.2; omega
  · intro p hp
    by_contra hne
    have h1 : p.1 ≠ m + 1 := fun h => hne (Subtype.ext h)
    have h2 := p.2
    exact hp ⟨p.1, by omega, by omega⟩ rfl

/-! ### Round by round -/

/-- The numbers of players at the beginning of the rounds, if as many games as possible are played
in each round: of `k` players `k / 2` leave. -/
def players (k : ℕ) : List ℕ :=
  if h : k ≤ 1 then [] else k :: players (k - k / 2)
termination_by k
decreasing_by omega

/-- The numbers of games in the rounds. -/
def rounds (k : ℕ) : List ℕ := (players k).map (· / 2)

theorem players_thousand : players 1000 = [1000, 500, 250, 125, 63, 32, 16, 8, 4, 2] := by
  simp [players]

/-- Certifies `comb.tally.eg-knockout`, round by round: the ten numbers of games, their sum, and
that one player has to wait in the fourth and the fifth round and in no other. -/
theorem round_by_round :
    rounds 1000 = [500, 250, 125, 62, 31, 16, 8, 4, 2, 1] ∧ (rounds 1000).sum = 999 ∧
    (players 1000).map (· % 2) = [0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  simp [rounds, players_thousand]

/-- Certifies `comb.tally.eg-knockout`: a thousand players, by the bijection with the losers and
round by round. -/
theorem thousand (hP : HasCount P 1000) (T : Tournament P m) :
    m = 999 ∧ (rounds 1000).sum = m := by
  have h := (games hP T).2
  exact ⟨h, round_by_round.2.1.trans h.symm⟩

/-- Certifies `comb.tally.eg-knockout`: the general claim, and the sum by rounds for `1000`. -/
theorem knockout :
    (∀ (P : Type*) (n m : ℕ), HasCount P n → Tournament P m → m = n - 1) ∧
    rounds 1000 = [500, 250, 125, 62, 31, 16, 8, 4, 2, 1] ∧ (rounds 1000).sum = 1000 - 1 ∧
    (players 1000).map (· % 2) = [0, 0, 0, 1, 1, 0, 0, 0, 0, 0] :=
  ⟨fun _ _ _ hP T => (games hP T).2, round_by_round⟩

end Arche.Lessons.First.W9Counting.Knockout
