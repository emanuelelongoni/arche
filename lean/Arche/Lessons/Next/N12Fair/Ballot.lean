import Arche.Lessons.Next.N12Fair.SharedE
import Arche.Lessons.Counting.Ballot

/-!
# The ballot theorem, read from the end

The orders of the votes, the value `vote S i = ±1` of the vote number `i` (counted from `0`) and the
set `winners` of the orders in which the first candidate is always strictly ahead are those of
`Counting/Ballot.lean`. All orders are equally likely.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.Ballot
open Finset Arche.Lessons.FiniteChance SharedE
open Martingale (cell Fair Stops)
open Counting.Ballot (Orders vote winners total ordersCard)
open scoped Classical

variable {m a : ℕ} [NeZero m]

/-- `S_k`, the lead after `k` votes. -/
def lead (S : Orders m a) (k : ℕ) : ℤ := ∑ i ∈ range k, vote S i

/-- The votes are observed from the last one to the first one. -/
def seen (i : ℕ) (S : Orders m a) : ℤ := vote S ((m - 1 - i : ℕ) : ℤ)

/-- The game after `t` rounds: `S_k / k` with `k = m - t`. -/
def game (t : ℕ) (S : Orders m a) : ℝ := lead S (m - t) / (m - t : ℕ)

omit [NeZero m] in
lemma lead_succ (S : Orders m a) (k : ℕ) : lead S (k + 1) = lead S k + vote S k :=
  sum_range_succ _ _

omit [NeZero m] in
lemma vote_unit (S : Orders m a) (i : ℤ) : vote S i = 1 ∨ vote S i = -1 := by
  unfold vote; split <;> simp

lemma lead_all (S : Orders m a) : lead S m = 2 * (a : ℤ) - m := total S

/-- What was observed after `t` rounds are the votes from the place `m - t` on. -/
lemma past_seen {t : ℕ} {S T : Orders m a} :
    past seen t S = past seen t T ↔ ∀ i, m - t ≤ i → i < m → vote S (i : ℕ) = vote T (i : ℕ) := by
  rw [past_iff]
  constructor
  · intro h i hi im
    have := h (m - 1 - i) (by omega)
    rwa [seen, seen, show m - 1 - (m - 1 - i) = i by omega] at this
  · intro h i hi
    have := NeZero.pos m
    exact h _ (by omega) (by omega)

/-! ## Step 1: a fair game -/

/-- Exchange the votes at two places. -/
def exchange (i j : ZMod m) : Orders m a ≃ Orders m a :=
  (Equiv.swap i j).finsetCongr.subtypeEquiv (by intro S; simp [Equiv.finsetCongr_apply])

omit [NeZero m] in
lemma vote_exchange (i j : ZMod m) (S : Orders m a) (k : ℤ) :
    vote (exchange i j S) k = if Equiv.swap i j (k : ZMod m) ∈ S.val then 1 else -1 := by
  have e : (k : ZMod m) ∈ (exchange i j S).val ↔ Equiv.swap i j (k : ZMod m) ∈ S.val := by
    change _ ∈ S.val.map (Equiv.swap i j).toEmbedding ↔ _
    simp [mem_map_equiv]
  simp only [vote, e]

omit [NeZero m] in
lemma cast_ne {i j : ℕ} (hi : i < m) (hj : j < m) (h : i ≠ j) : (i : ZMod m) ≠ j := by
  intro e
  apply_fun ZMod.val at e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
  exact h e

/-- If the last `t` votes are known, each of the first `m - t` votes is as good as any other. -/
lemma alike {t i j : ℕ} (hi : i < m - t) (hj : j < m - t) (A : History ℤ) :
    ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, vote S i =
      ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, vote S j := by
  have keep (S : Orders m a) : past seen t (exchange (i : ZMod m) j S) = past seen t S := by
    refine past_seen.2 fun k hk km => ?_
    rw [vote_exchange, vote, Int.cast_natCast, Equiv.swap_apply_of_ne_of_ne
      (cast_ne km (by omega) (by omega)) (cast_ne km (by omega) (by omega))]
  refine sum_equiv (exchange (i : ZMod m) j) (fun S => by simp [cell, keep]) fun S _ => ?_
  rw [vote_exchange, Int.cast_natCast, Equiv.swap_apply_right, vote, Int.cast_natCast]

/-- The numbers `S_m / m, S_{m-1} / (m-1), …, S_1 / 1` form a martingale. -/
lemma fair [Nonempty (Orders m a)] :
    IsMartingale (Space.uniform (Orders m a)) seen game (m - 1) := by
  constructor
  · -- the votes that were seen determine how many are left for each candidate
    intro t ht S T e
    have rest : ∑ i ∈ Ico (m - t) m, vote S (i : ℕ) = ∑ i ∈ Ico (m - t) m, vote T (i : ℕ) :=
      sum_congr rfl fun i hi => past_seen.1 e i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2
    have cut (S : Orders m a) : lead S (m - t) + ∑ i ∈ Ico (m - t) m, vote S (i : ℕ) = lead S m :=
      sum_range_add_sum_Ico _ (Nat.sub_le m t)
    have := cut S; have := cut T
    rw [lead_all] at *
    rw [game, game, show lead S (m - t) = lead T (m - t) by omega]
  · intro t ht A
    obtain ⟨k, hk⟩ : ∃ k, m - t = k + 1 := ⟨m - t - 1, by omega⟩
    have hk' : m - (t + 1) = k := by omega
    have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    simp only [Space.uniform, ← mul_sum, game, hk, hk', ← sum_div]
    congr 1
    -- the mean of the vote number `k + 1` is `S_{k+1} / (k + 1)`
    have mean : ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, lead S (k + 1) =
        (k + 1 : ℕ) * ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, vote S k := by
      simp only [lead]
      rw [sum_comm, sum_congr rfl fun i hi =>
        alike (t := t) (j := k) (by have := mem_range.1 hi; omega) (by omega) A]
      simp
    have last : ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, lead S (k + 1) =
        ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, lead S k +
          ∑ S ∈ cell (past (seen (m := m) (a := a))) t A, vote S k := by
      simp only [lead_succ, sum_add_distrib]
    have mean' := congrArg (Int.cast (R := ℝ)) mean
    have last' := congrArg (Int.cast (R := ℝ)) last
    push_cast at mean' last' ⊢
    rw [div_eq_div_iff k0.ne' (by positivity)]
    linear_combination (-(k + 1 : ℝ)) * last' + mean'

/-! ## Step 2: stop at the first tie -/

/-- Stop at the first tie, counted from the end, and at the first vote if there is none. -/
def stop (S : Orders m a) : ℕ :=
  if h : ∃ t < m - 1, lead S (m - t) = 0 then Nat.find h else m - 1

omit [NeZero m] in
lemma stop_le (S : Orders m a) : stop S ≤ m - 1 := by
  unfold stop
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

omit [NeZero m] in
lemma stop_iff (S : Orders m a) {t : ℕ} (ht : t < m - 1) :
    stop S ≤ t ↔ ∃ s ≤ t, lead S (m - s) = 0 := by
  unfold stop
  split_ifs with h
  · rw [Nat.find_le_iff]
    exact exists_congr fun s => and_congr_right fun st => and_iff_right (by omega)
  · exact iff_of_false (by omega) fun ⟨s, st, e⟩ => h ⟨s, by omega, e⟩

/-- At the end one has `1` if the first candidate is always strictly ahead, and `0` otherwise. -/
lemma at_end (b : ℕ) (hab : b < a) (hm : m = a + b) (S : Orders m a) :
    game (stop S) S = if S ∈ winners m a then 1 else 0 := by
  have win : S ∈ winners m a ↔ ∀ k, 0 < k → k ≤ m → 0 < lead S k := by
    simp only [winners, mem_filter, mem_univ, true_and, Counting.Cycle.Good, zero_add]; rfl
  have m0 : 0 < m := by omega
  have top : 0 < lead S m := by rw [lead_all]; omega
  have first : lead S 1 = vote S 0 := by simp [lead]
  split_ifs with w
  · rw [win] at w
    have none : ¬ ∃ t < m - 1, lead S (m - t) = 0 := fun ⟨t, ht, e⟩ =>
      (w (m - t) (by omega) (by omega)).ne' e
    have one : lead S 1 = 1 := by
      have := w 1 one_pos m0
      rcases vote_unit S 0 with h | h <;> omega
    rw [stop, dite_eq_right none, game, show m - (m - 1) = 1 by omega, one]
    simp
  · -- some `S_k` is not positive; the last such `S_k` is `0`, as the lead changes by `1`
    rw [win] at w
    push Not at w
    obtain ⟨k, k0, km, hk⟩ := w
    let j := Nat.findGreatest (fun k => lead S k ≤ 0) m
    have jle : lead S j ≤ 0 := Nat.findGreatest_spec (P := fun k => lead S k ≤ 0) km hk
    have kj : k ≤ j := Nat.le_findGreatest km hk
    have jm : j < m := (Nat.findGreatest_le m).lt_of_ne fun e => by
      change j = m at e; rw [e] at jle; omega
    have next : ¬ lead S (j + 1) ≤ 0 :=
      Nat.findGreatest_is_greatest (P := fun k => lead S k ≤ 0) (Nat.lt_succ_self j) jm
    have zero : lead S j = 0 := by
      have := lead_succ S j
      rcases vote_unit S j with h | h <;> omega
    have j1 : j ≠ 1 := fun e => by
      rw [e, first] at zero
      rcases vote_unit S 0 with h | h <;> omega
    have tie : ∃ t < m - 1, lead S (m - t) = 0 :=
      ⟨m - j, by omega, by rwa [show m - (m - j) = j by omega]⟩
    rw [stop, dite_eq_left tie, game, (Nat.find_spec tie).2]
    simp

/-- `comb.count.ballot.proof-by-a-fair-game`. The first candidate gets `a` votes and the second one
`b < a`. If all orders are equally likely, the first one is always strictly ahead with the chance
`(a - b) / (a + b)`; so this is the share of the good orders among all `(a + b).choose a`. -/
theorem ballot (a b : ℕ) (h : b < a) :
    letI : NeZero (a + b) := ⟨by omega⟩
    (∀ hne : Nonempty (Orders (a + b) a), Space.P (Space.uniform (Orders (a + b) a))
      (fun S => ∀ k, 0 < k → k ≤ a + b → 0 < lead S k) = ((a : ℝ) - b) / (a + b)) ∧
    Fintype.card (Orders (a + b) a) = (a + b).choose a ∧
    (#{S : Orders (a + b) a | ∀ k, 0 < k → k ≤ a + b → 0 < lead S k} : ℝ) =
      ((a : ℝ) - b) / (a + b) * (a + b).choose a := by
  let _ : NeZero (a + b) := ⟨by omega⟩
  have card : Fintype.card (Orders (a + b) a) = (a + b).choose a := ordersCard _ _
  have win (S : Orders (a + b) a) :
      S ∈ winners (a + b) a ↔ ∀ k, 0 < k → k ≤ a + b → 0 < lead S k := by
    simp only [winners, mem_filter, mem_univ, true_and, Counting.Cycle.Good, zero_add]; rfl
  have chance (hne : Nonempty (Orders (a + b) a)) :
      Space.P (Space.uniform (Orders (a + b) a))
        (fun S => ∀ k, 0 < k → k ≤ a + b → 0 < lead S k) = ((a : ℝ) - b) / (a + b) := by
    have stopping := Martingale.stopping _ _ _ stop (fair (m := a + b) (a := a)).fair (fun t ht S T e => by
      have k (s) (hs : s ≤ t) : lead S (a + b - s) = lead T (a + b - s) := by
        have := (fair (m := a + b) (a := a)).known s (by omega) S T (past_mono hs e)
        have p : ((a + b - s : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : a + b - s ≠ 0)
        rw [game, game, div_left_inj₀ p] at this
        exact_mod_cast this
      rw [stop_iff S ht, stop_iff T ht]
      exact exists_congr fun s => and_congr_right fun hs => by rw [k s hs]) stop_le
    have start (S : Orders (a + b) a) : game 0 S = ((a : ℝ) - b) / (a + b) := by
      rw [game, Nat.sub_zero, lead_all]
      push_cast; ring
    simp only [at_end b h rfl, win] at stopping
    rw [show (game 0 : Orders (a + b) a → ℝ) = fun _ => ((a : ℝ) - b) / (a + b) from
      funext start, Space.const] at stopping
    exact stopping
  refine ⟨chance, card, ?_⟩
  have pos : 0 < (a + b).choose a := Nat.choose_pos (by omega)
  have hne : Nonempty (Orders (a + b) a) := Fintype.card_pos_iff.1 (by rw [card]; exact pos)
  have c := chance hne
  rw [Space.P, Space.uniformE, card, sum_boole, div_eq_iff (by exact_mod_cast pos.ne')] at c
  exact c

end Arche.Lessons.Next.N12Fair.Ballot
