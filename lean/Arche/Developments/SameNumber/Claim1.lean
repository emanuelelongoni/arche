import Arche.Lessons.First.W9Counting.Knockout

set_option autoImplicit false

namespace Arche.Developments.SameNumber.Claim1

open Arche.Lessons.First.W9Counting.Number Arche.Lessons.First.W9Counting.Knockout

/-!
Certificate for the claim `m1` of `dev.comb.tally.rules.same-number`, stated in the opening.

`HasCount P n` says that there is a bijection from `{1, …, n}` to `P`. A `Tournament P m` is a
sequence of `m` games between players of `P`: the two players of a game are different, neither has
lost an earlier game, and at the end exactly one player has lost no game. The proof (`games`) sends
each game to its loser, as the reading does. `players k` lists the numbers of players at the
beginning of the rounds if of `k` players `k / 2` (rounded down) leave in each round, until at most
one is left, and `rounds k` lists the numbers `k / 2` of games in the rounds.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- every tournament with `n` players has `n - 1` games (and there is at least one player)
    (∀ (P : Type*) (n m : ℕ), HasCount P n → Tournament P m → 1 ≤ n ∧ m = n - 1) ∧
    -- for `1000` players there are `999` games
    (∀ (P : Type*) (m : ℕ), HasCount P 1000 → Tournament P m → m = 999) ∧
    -- for every `n ≥ 1` there is a tournament with `n` players
    (∀ n : ℕ, 1 ≤ n → HasCount (Seg n) n ∧ Nonempty (Tournament (Seg n) (n - 1))) ∧
    -- the number of players goes from `k` to `k - k / 2` in a round with `k / 2` games
    ((∀ k : ℕ, k ≤ 1 → rounds k = []) ∧ ∀ k : ℕ, 1 < k → rounds k = k / 2 :: rounds (k - k / 2)) ∧
    -- for `1000` players these are the ten numbers of the reading, with the sum `999`
    rounds 1000 = [500, 250, 125, 62, 31, 16, 8, 4, 2, 1] ∧
    500 + 250 + 125 + 62 + 31 + 16 + 8 + 4 + 2 + 1 = 999 ∧
    -- somebody has to wait in the fourth and in the fifth round, and in no other
    (players 1000).map (· % 2) = [0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  refine ⟨fun P n m hP T => games hP T, fun P m hP T => (games hP T).2, fun n hn => ?_,
    ⟨fun k hk => ?_, fun k hk => ?_⟩, round_by_round.1, by norm_num, round_by_round.2.2⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨⟨id, Function.bijective_id⟩, exists_tournament m⟩
  · rw [rounds, players]; simp [hk]
  · rw [rounds, players]; simp [rounds, Nat.not_le.2 hk]

end Arche.Developments.SameNumber.Claim1
