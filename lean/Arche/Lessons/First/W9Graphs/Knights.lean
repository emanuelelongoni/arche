import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Cycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Arche.Lessons.First.W9Graphs.Connected

namespace Arche.Lessons.First.W9Graphs.Knights

/-- A cell, given by its row from above and its column from the left. -/
abbrev Cell := Fin 3 × Fin 3

/-- The number of a cell: row by row `1,2,3`, then `4,5,6`, then `7,8,9`. -/
def number (c : Cell) : ℕ := 3 * c.1 + c.2 + 1

/-- Two rows, or two columns, at the distance `d`. -/
def Apart (d : ℕ) (i j : Fin 3) : Prop := i.val + d = j.val ∨ j.val + d = i.val

/-- Two cells in one direction and one cell sideways. -/
def Jump (c d : Cell) : Prop :=
  (Apart 2 c.1 d.1 ∧ Apart 1 c.2 d.2) ∨ (Apart 1 c.1 d.1 ∧ Apart 2 c.2 d.2)

instance : DecidableRel Jump := fun _ _ => by unfold Jump Apart; infer_instance

/-- The four knights, named by their first cells: `0` on `1`, `1` on `7`, `2` on `9`, `3` on `3`. -/
abbrev Knight := Fin 4

def White (k : Knight) : Prop := k = 0 ∨ k = 3
def Black (k : Knight) : Prop := k = 1 ∨ k = 2

/-- A position: four different cells for the four knights. -/
abbrev Position := Knight ↪ Cell

/-- The first position. -/
def start : Position := ⟨![(0, 0), (2, 0), (2, 2), (0, 2)], by decide⟩

/-- A move: one knight jumps to an empty cell, and the others stay. -/
def Move (p q : Position) : Prop :=
  ∃ k, Jump (p k) (q k) ∧ (∀ j, p j ≠ q k) ∧ ∀ j, j ≠ k → q j = p j

/-- `q` can be reached from `p` in exactly `n` moves. -/
inductive Moves : ℕ → Position → Position → Prop
  | refl (p) : Moves 0 p p
  | step {n p q r} : Moves n p q → Move q r → Moves (n + 1) p r

/-! ### The graph -/

/-- The ring `1, 6, 7, 2, 9, 4, 3, 8`, with places counted modulo `8`. -/
def ring : ZMod 8 → Cell :=
  (![(0, 0), (1, 2), (2, 0), (0, 1), (2, 2), (1, 0), (0, 2), (2, 1)] : Fin 8 → Cell)

lemma ring_numbers : ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).map (fun i => number (ring i)) =
    [1, 6, 7, 2, 9, 4, 3, 8] := by decide

lemma ring_injective : Function.Injective ring := by decide

/-- The cell `5` has no neighbour, and every other cell is on the ring. -/
lemma middle : (∀ c, ¬Jump (1, 1) c) ∧ number (1, 1) = 5 ∧ ∀ c, c ≠ (1, 1) ↔ ∃ i, ring i = c := by
  decide

/-- On the ring exactly the consecutive places are joined. -/
lemma ring_jump : ∀ i j : ZMod 8, Jump (ring i) (ring j) ↔ j = i + 1 ∨ j = i - 1 := by decide

/-! ### The order around the ring

The walks of the knights along the ring are recorded by whole numbers: the knight `k` is `x k` places
from the cell `1`, where full rounds count. That none has passed another one means
`x 0 < x 1 < x 2 < x 3 < x 0 + 8`. -/

structure Order (x : Knight → ℤ) (p : Position) : Prop where
  place : ∀ k, p k = ring (x k)
  h01 : x 0 < x 1
  h12 : x 1 < x 2
  h23 : x 2 < x 3
  h30 : x 3 < x 0 + 8

/-- The first places. -/
def first : Knight → ℤ := ![0, 2, 4, 6]

lemma order_start : Order first start where
  place := by decide
  h01 := by decide
  h12 := by decide
  h23 := by decide
  h30 := by decide

lemma ring_eq (m n : ℤ) : ring m = ring n ↔ (8 : ℤ) ∣ n - m := by
  rw [ring_injective.eq_iff]
  exact ZMod.intCast_eq_intCast_iff_dvd_sub m n 8

/-- One move changes one number by one, and no knight passes another one, since it would have to
enter the place where the other one stands. -/
lemma order_move {x : Knight → ℤ} {p q : Position} (o : Order x p) (m : Move p q) :
    ∃ y, Order y q ∧ ∑ k, |y k - x k| = 1 := by
  obtain ⟨k, jump, empty, stay⟩ := m
  -- The new cell of `k` is a neighbouring place of the ring.
  have next : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ q k = ring ((x k + s : ℤ)) := by
    have on : q k ≠ (1, 1) := by
      intro h
      rw [h] at jump
      exact middle.1 _ (by unfold Jump Apart at *; tauto)
    obtain ⟨j, hj⟩ := (middle.2.2 _).mp on
    rw [o.place k, ← hj, ring_jump] at jump
    rcases jump with h | h
    · exact ⟨1, .inl rfl, by rw [← hj, h]; push_cast; rfl⟩
    · exact ⟨-1, .inr rfl, by rw [← hj, h]; push_cast; rw [sub_eq_add_neg]⟩
  obtain ⟨s, hs, new⟩ := next
  have free (j : Knight) : ¬(8 : ℤ) ∣ x k + s - x j := by
    rw [← ring_eq, ← o.place j, ← new]
    exact empty j
  have place (j : Knight) : q j = ring ((Function.update x k (x k + s) j : ℤ)) := by
    by_cases h : j = k
    · subst h; rw [Function.update_self, new]
    · rw [Function.update_of_ne h, stay j h, o.place j]
  have f0 := free 0
  have f1 := free 1
  have f2 := free 2
  have f3 := free 3
  obtain ⟨-, h01, h12, h23, h30⟩ := o
  refine ⟨Function.update x k (x k + s), ⟨place, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals
    fin_cases k <;> rcases hs with rfl | rfl <;>
      simp [Function.update, Fin.sum_univ_four] at f0 f1 f2 f3 ⊢ <;> omega

/-- The order of the knights around the ring never changes, and after `n` moves they have gone at
most `n` places in all. -/
lemma order {n : ℕ} {p q : Position} (m : Moves n p q) {x : Knight → ℤ} (o : Order x p) :
    ∃ y, Order y q ∧ ∑ k, |y k - x k| ≤ n := by
  induction m with
  | refl => exact ⟨x, o, by simp⟩
  | step _ last ih =>
    obtain ⟨y, hy, sum⟩ := ih o
    obtain ⟨z, hz, one⟩ := order_move hy last
    refine ⟨z, hz, ?_⟩
    calc ∑ k, |z k - x k| ≤ ∑ k, (|z k - y k| + |y k - x k|) :=
          Finset.sum_le_sum fun k _ => abs_sub_le _ _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib, one]; push_cast; linarith

/-! ### The answers -/

/-- White below, on `7` and `9`, and black above, on `1` and `3`. -/
def Exchanged (p : Position) : Prop :=
  (∀ k, White k → number (p k) = 7 ∨ number (p k) = 9) ∧
    ∀ k, Black k → number (p k) = 1 ∨ number (p k) = 3

/-- Equal colours in opposite corners: one colour on `1` and `9`, the other one on `3` and `7`. -/
def Crossed (p : Position) : Prop :=
  ((∀ k, White k → number (p k) = 1 ∨ number (p k) = 9) ∧
    ∀ k, Black k → number (p k) = 3 ∨ number (p k) = 7) ∨
  ((∀ k, White k → number (p k) = 3 ∨ number (p k) = 7) ∧
    ∀ k, Black k → number (p k) = 1 ∨ number (p k) = 9)

/-- The corners `1, 7, 9, 3` are the places `0, 2, 4, 6` of the ring. -/
lemma corner (m : ℤ) : (number (ring m) = 1 ↔ (8 : ℤ) ∣ m) ∧
    (number (ring m) = 7 ↔ (8 : ℤ) ∣ m - 2) ∧ (number (ring m) = 9 ↔ (8 : ℤ) ∣ m - 4) ∧
    (number (ring m) = 3 ↔ (8 : ℤ) ∣ m - 6) := by
  have c : ∀ i : ZMod 8, (number (ring i) = 1 ↔ i = 0) ∧ (number (ring i) = 7 ↔ i - 2 = 0) ∧
      (number (ring i) = 9 ↔ i - 4 = 0) ∧ (number (ring i) = 3 ↔ i - 6 = 0) := by decide
  have z (n : ℤ) : (8 : ℤ) ∣ n ↔ (n : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 8).symm
  have := c m
  simpa only [z, Int.cast_sub, Int.cast_ofNat] using this

/-- The order tells which knight ends where: all go the same number of full rounds and four places
more. -/
lemma opposite {x : Knight → ℤ} {p : Position} (o : Order x p) (e : Exchanged p) :
    ∃ m : ℤ, ∀ k, x k = first k + 4 + 8 * m := by
  have w0 := e.1 0 (.inl rfl)
  have w3 := e.1 3 (.inr rfl)
  have b1 := e.2 1 (.inl rfl)
  have b2 := e.2 2 (.inr rfl)
  rw [o.place, (corner _).1, (corner _).2.2.2] at b1 b2
  rw [o.place, (corner _).2.1, (corner _).2.2.1] at w0 w3
  obtain ⟨-, h01, h12, h23, h30⟩ := o
  refine ⟨(x 0 - 4) / 8, fun k => ?_⟩
  fin_cases k <;> simp [first] <;> omega

/-- Fewer than `16` moves do not suffice: each knight goes at least four places. -/
lemma sixteen {n : ℕ} {p : Position} (m : Moves n start p) (e : Exchanged p) : 16 ≤ n := by
  obtain ⟨y, o, sum⟩ := order m order_start
  obtain ⟨r, hr⟩ := opposite o e
  have four (k : Knight) : 4 ≤ |y k - first k| := by
    rw [hr k, le_abs]
    omega
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => four k
  simp at this
  have h : (16 : ℤ) ≤ n := by linarith
  exact_mod_cast h

/-- In a crossed position the colours around the ring alternate, against the order. -/
lemma never {n : ℕ} {p : Position} (m : Moves n start p) : ¬Crossed p := by
  obtain ⟨x, o, -⟩ := order m order_start
  rintro (e | e)
  all_goals
    have w0 := e.1 0 (.inl rfl)
    have w3 := e.1 3 (.inr rfl)
    have b1 := e.2 1 (.inl rfl)
    have b2 := e.2 2 (.inr rfl)
    simp only [o.place, corner] at w0 w3 b1 b2
    obtain ⟨-, h01, h12, h23, h30⟩ := o
    omega

/-- The position after `n` of the `16` moves: all knights in turn move by one place, first the
knight `0`, then `1`, `2`, `3`, and this four times. The knight `k` has made `(n + 3 - k) / 4`
moves. -/
def lap (n : Fin 17) : Position :=
  ⟨fun k => ring ((2 * k + (n + 3 - k) / 4 : ℕ) : ZMod 8), by revert n; decide⟩

lemma lap_moves : ∀ (n : ℕ) (h : n < 17), Moves n start (lap ⟨n, h⟩)
  | 0, _ => by
    have : lap 0 = start := by ext k : 1; revert k; decide
    exact this ▸ Moves.refl (lap 0)
  | n + 1, h => by
    refine .step (lap_moves n (by omega)) ?_
    have all : ∀ i : Fin 16, ∃ k, Jump (lap i.castSucc k) (lap i.succ k) ∧
        (∀ j, lap i.castSucc j ≠ lap i.succ k) ∧
        ∀ j, j ≠ k → lap i.succ j = lap i.castSucc j := by decide
    exact all ⟨n, by omega⟩

/-- At the end each knight stands at the opposite place of the ring. -/
lemma lap_end : ∀ k, number (lap 16 k) = (![9, 3, 1, 7] : Fin 4 → ℕ) k := by decide

/-! ### The graph of positions -/

/-- The positions with all four knights on the ring. -/
abbrev OnRing := {p : Position // ∀ k, ∃ i, p k = ring i}

lemma move_symm {p q : Position} (m : Move p q) : Move q p := by
  obtain ⟨k, jump, empty, stay⟩ := m
  have back : ∀ c d, Jump c d → Jump d c := by decide
  refine ⟨k, back _ _ jump, fun j h => ?_, fun j hj => (stay j hj).symm⟩
  by_cases hj : j = k
  · subst hj; exact empty j h.symm
  · rw [stay j hj] at h; exact hj (p.injective h)

/-- Two positions are joined if one move leads from one to the other. -/
def positions : SimpleGraph OnRing where
  Adj p q := Move p.1 q.1
  symm := ⟨fun _ _ => move_symm⟩
  loopless := ⟨fun _ ⟨k, _, empty, _⟩ => empty k rfl⟩

instance : DecidablePred White := fun _ => by unfold White; infer_instance

/-- What stands on a cell: `true` for white, `false` for black, `none` for an empty cell. -/
def content (p : Position) (c : Cell) : Option Bool :=
  if ∃ k, White k ∧ p k = c then some true else if ∃ k, p k = c then some false else none

/-- The colours that one meets on a round of the ring from the place `i` on. -/
def round (p : Position) (i : ZMod 8) : List Bool :=
  (List.range 8).filterMap fun n : ℕ => content p (ring (i + n))

/-- The order of the colours around the ring, without a first place. -/
def colours (p : Position) : Cycle Bool := round p 0

/-- It does not matter where the round begins. -/
lemma round_eq (p : Position) (i : ZMod 8) : (round p i : Cycle Bool) = colours p := by
  have next (i : ZMod 8) : (round p (i + 1) : Cycle Bool) = round p i := by
    rw [Cycle.coe_eq_coe]
    have first : round p i = (content p (ring i)).toList ++
        (List.range 7).filterMap (fun n : ℕ => content p (ring (i + 1 + n))) := by
      rw [round, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      have : (fun n : ℕ => content p (ring (i + 1 + n))) =
          (fun n : ℕ => content p (ring (i + n))) ∘ Nat.succ := by
        funext n
        simp only [Function.comp, Nat.cast_succ, add_assoc, add_comm (1 : ZMod 8)]
      rw [this]
      cases h : content p (ring i) <;> simp [h]
    have last : round p (i + 1) =
        (List.range 7).filterMap (fun n : ℕ => content p (ring (i + 1 + n))) ++
          (content p (ring i)).toList := by
      have eight : i + 1 + 7 = i := by clear * -; revert i; decide
      rw [round, List.range_succ, List.filterMap_append]
      cases h : content p (ring i) <;> simp [eight, h]
    rw [first, last]
    exact List.isRotated_append
  have all (n : ℕ) : (round p n : Cycle Bool) = colours p := by
    induction n with
    | zero => simp [colours]
    | succ n ih => rw [Nat.cast_succ, next, ih]
  simpa using all i.val

/-- A move to the next place: a round that begins at the old place meets the same colours. -/
lemma colours_forward {p q : Position} {k : Knight} {i : ZMod 8} (old : p k = ring i)
    (new : q k = ring (i + 1)) (empty : ∀ j, p j ≠ q k) (stay : ∀ j, j ≠ k → q j = p j) :
    colours p = colours q := by
  have pi : content p (ring (i + 1)) = none := by
    have free (j : Knight) : p j ≠ ring (i + 1) := new ▸ empty j
    simp [content, free]
  have away (j : Knight) : q j ≠ ring i := by
    by_cases hj : j = k
    · subst hj; rw [← old]; exact (empty j).symm
    · rw [stay j hj, ← old]; exact fun h => hj (p.injective h)
  have qi : content q (ring i) = none := by simp [content, away]
  have same : content q (ring (i + 1)) = content p (ring i) := by
    simp [content, ← old, ← new]
  have rest (n : ZMod 8) (h0 : n ≠ 0) (h1 : n ≠ 1) :
      content p (ring (i + n)) = content q (ring (i + n)) := by
    have iff (j : Knight) : p j = ring (i + n) ↔ q j = ring (i + n) := by
      by_cases hj : j = k
      · subst hj
        rw [old, new, ring_injective.eq_iff, ring_injective.eq_iff]
        simp [h0, h1.symm]
      · rw [stay j hj]
    simp only [content, iff]
  rw [← round_eq p i, ← round_eq q i]
  congr 1
  have r2 := rest 2 (by decide) (by decide)
  have r3 := rest 3 (by decide) (by decide)
  have r4 := rest 4 (by decide) (by decide)
  have r5 := rest 5 (by decide) (by decide)
  have r6 := rest 6 (by decide) (by decide)
  have r7 := rest 7 (by decide) (by decide)
  simp only [round, List.filterMap_nil, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.filterMap_cons,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, pi, qi, same, r2, r3, r4, r5, r6, r7]

/-- The order of the colours has the same value at neighbours. -/
lemma colours_move {p q : OnRing} (e : positions.Adj p q) : colours p.1 = colours q.1 := by
  have m := e
  obtain ⟨k, jump, empty, stay⟩ := m
  obtain ⟨i, hi⟩ := p.2 k
  obtain ⟨j, hj⟩ := q.2 k
  have step := jump
  rw [hi, hj, ring_jump] at step
  rcases step with rfl | rfl
  · exact colours_forward hi hj empty stay
  · -- the move back goes to the next place
    have old : ∀ l, q.1 l ≠ p.1 k := fun l h => by
      by_cases hl : l = k
      · subst hl; exact empty l h.symm
      · rw [stay l hl] at h; exact hl (p.1.injective h)
    exact (colours_forward hj (by rw [hi, sub_add_cancel]) old
      fun l hl => (stay l hl).symm).symm

/-- The first position. -/
def begin : OnRing := ⟨start, by decide⟩

/-- White on `1` and `9`, black on `7` and `3`. -/
def crossed : OnRing := ⟨⟨![(0, 0), (2, 0), (0, 2), (2, 2)], by decide⟩, by decide⟩

/-- White, black, black, white at the beginning, and alternating colours in the other position. -/
lemma colours_values : colours begin.1 = ([true, false, false, true] : List Bool) ∧
    colours crossed.1 = ([true, false, true, false] : List Bool) := by decide

lemma colours_differ : colours begin.1 ≠ colours crossed.1 := by
  rw [colours_values.1, colours_values.2]
  decide

/-- By part (c) of `comb.walks.connected` the graph of positions is not connected. -/
lemma not_connected : ¬positions.Connected := by
  intro con
  have : Nonempty OnRing := ⟨begin⟩
  have c : Connected.OnlyConstant.{0, 0} positions :=
    ((Connected.three positions).out 1 3).mp con.preconnected
  exact colours_differ (c _ (fun p => colours p.1) (fun _ _ => colours_move) begin crossed)

/-- `comb.walks.eg-knights`. The exchange is possible in `16` moves and not in fewer; when the
colours are exchanged, each knight stands on the opposite corner; and equal colours never stand in
opposite corners. In the graph of positions on the ring, the order of the colours has the same value at
neighbours and is not constant, and the graph is not connected. -/
theorem knights :
    (∃ p, Exchanged p ∧ Moves 16 start p) ∧
    (∀ n p, Moves n start p → Exchanged p → 16 ≤ n ∧ p = lap 16) ∧
    (∀ n p, Moves n start p → ¬Crossed p) ∧
    (∀ p q, positions.Adj p q → colours p.1 = colours q.1) ∧
    (∃ p q : OnRing, colours p.1 ≠ colours q.1) ∧ ¬positions.Connected := by
  refine ⟨⟨lap 16, ?_, lap_moves 16 (by omega)⟩, fun n p m e => ⟨sixteen m e, ?_⟩,
    fun n p => never, fun _ _ => colours_move, ⟨begin, crossed, colours_differ⟩, not_connected⟩
  · constructor
    · rintro k (rfl | rfl) <;> simp [lap_end]
    · rintro k (rfl | rfl) <;> simp [lap_end]
  · obtain ⟨x, o, -⟩ := order m order_start
    obtain ⟨r, hr⟩ := opposite o e
    have same : ∀ k, ring ((first k + 4 : ℤ)) = lap 16 k := by decide
    ext k : 1
    rw [o.place, ← same k, ring_eq, hr k]
    omega

end Arche.Lessons.First.W9Graphs.Knights
