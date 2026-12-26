import Arche.Lessons.Next.N7Moves.Words

namespace Arche.Lessons.Next.N7Moves.TwiceAhead
open Finset Words LatticePaths.Cycle

/-! ### A vote for B takes k steps down -/

/-- The orders of counting `a` votes for `A` (`true`) and `b` votes for `B` (`false`). -/
def orders (a b : ℕ) : Finset (List Bool) := words true false a b

/-- After every vote `A` has more than `k` times as many votes as `B`. -/
def Leads (k : ℕ) (l : List Bool) : Prop :=
  ∀ r, 0 < r → r ≤ l.length → k * (l.take r).count false < (l.take r).count true

instance (k : ℕ) : DecidablePred (Leads k) := fun l => inferInstanceAs (Decidable
  (∀ r, 1 ≤ r → r ≤ l.length → k * (l.take r).count false < (l.take r).count true))

/-- A vote for `A` counts as `1` and a vote for `B` as `-k`. -/
def value (k : ℕ) (v : Bool) : ℤ := if v then 1 else -k

/-- After `u` votes for `A` and `v` votes for `B` the partial sum is `u - kv`. -/
lemma partial_sum (k : ℕ) (l : List Bool) :
    (l.map (value k)).sum = l.count true - k * l.count false := by
  induction l with
  | nil => simp
  | cons v l ih => cases v <;> simp [value, ih] <;> ring

/-- Step 1. -/
lemma leads_iff (k : ℕ) (l : List Bool) : Leads k l ↔ Positive (l.map (value k)) := by
  refine forall_congr' fun r => ?_
  rw [List.length_map, ← List.map_take, partial_sum, sub_pos]
  norm_cast

/-- Step 2. There are `m` times as many pairs of an order and a good starting place as good
orders, and each order has `s = a - kb` good places by part (a) of comb.paths.cycle. -/
lemma count (k a b : ℕ) (h : k * b < a) :
    (a + b) * #{l ∈ orders a b | Leads k l} = (a - k * b) * #(orders a b) := by
  classical
  have := pairs (orders a b) (value k) (a + b) (a - k * b) (fun l hl => length_eq hl)
    (fun l hl j => rotate_mem hl j) (fun l hl => by
      have sum : (l.map (value k)).sum = ((a - k * b : ℕ) : ℤ) := by
        rw [partial_sum, count_fst (by decide) hl, count_snd (by decide) hl]
        push_cast [h.le]
        ring
      have good := cycle.1 _ _ sum (by omega) fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        cases v <;> simp [value]
      rw [List.length_map, length_eq hl] at good
      exact_mod_cast good)
  simpa only [leads_iff] using this

/-- x.comb.moves.twice-ahead.solution. All `C(a+b, a)` orders are equally likely, so the
likelihood is the quotient of the two numbers. -/
theorem twiceAhead :
    (∀ k a b : ℕ, 1 ≤ k → k * b < a →
      #(orders a b) = (a + b).choose a ∧
      (#{l ∈ orders a b | Leads k l} : ℚ) / #(orders a b) = (a - k * b) / (a + b) ∧
      (#{l ∈ orders a b | Leads k l} : ℚ) = (a - k * b) / (a + b) * (a + b).choose a) ∧
    #{l ∈ orders 5 2 | Leads 2 l} = 3 ∧ #(orders 5 2) = 21 ∧
    (#{l ∈ orders 5 2 | Leads 2 l} : ℚ) / #(orders 5 2) = 1 / 7 := by
  have c (a b : ℕ) : #(orders a b) = (a + b).choose a := card_words (by decide) a b
  have all : ∀ k a b : ℕ, k * b < a →
      (#{l ∈ orders a b | Leads k l} : ℚ) = (a - k * b) / (a + b) * (a + b).choose a := by
    intro k a b h
    have e : ((a:ℚ) + b) * #{l ∈ orders a b | Leads k l} = (a - k * b) * #(orders a b) := by
      have := congrArg (Nat.cast (R := ℚ)) (count k a b h)
      push_cast [h.le] at this
      exact this
    have pos : (0:ℚ) < a + b := by
      have : 0 < a := by omega
      positivity
    rw [c] at e
    field_simp
    linear_combination e
  have three : #{l ∈ orders 5 2 | Leads 2 l} = 3 := by
    have := count 2 5 2 (by decide)
    rw [c, show Nat.choose (5 + 2) 5 = 21 by decide] at this
    omega
  have total : #(orders 5 2) = 21 := by rw [c]; decide
  refine ⟨fun k a b _ h => ⟨c a b, ?_, all k a b h⟩, three, total, ?_⟩
  · have : ((a + b).choose a : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
    rw [all k a b h, c, mul_div_assoc, div_self this, mul_one]
  · rw [three, total]; norm_num

/-! ### Six places and three rotations -/

instance : DecidablePred Positive := fun l => inferInstanceAs (Decidable
  (∀ r, 1 ≤ r → r ≤ l.length → 0 < (l.take r).sum))

instance (l : List ℤ) : DecidablePred (Good l) := fun j =>
  inferInstanceAs (Decidable (Positive (l.rotate j)))

/-- The orders with four votes for `A = 1` and two for `B = -1`. -/
def fourTwo : Finset (List ℤ) := words 1 (-1) 4 2

/-- The circle of a sequence of six: the set of its rotations. -/
def circle (l : List ℤ) : Finset (List ℤ) := (range 6).image l.rotate

/-- The circles of all these orders. -/
def circles : Finset (Finset (List ℤ)) := fourTwo.image circle

/-- comb.moves.eg-same-turns. -/
theorem sameTurns :
    -- The sequence `AABAAB`, its sum, its six starting places and its partial sums.
    (([1, 1, -1, 1, 1, -1] : List ℤ).sum = 2 ∧
      (List.range 6).map ([1, 1, -1, 1, 1, -1] : List ℤ).rotate =
        [[1, 1, -1, 1, 1, -1], [1, -1, 1, 1, -1, 1], [-1, 1, 1, -1, 1, 1],
         [1, 1, -1, 1, 1, -1], [1, -1, 1, 1, -1, 1], [-1, 1, 1, -1, 1, 1]] ∧
      #(circle [1, 1, -1, 1, 1, -1]) = 3 ∧
      (List.range 6).map (fun r => (([1, 1, -1, 1, 1, -1] : List ℤ).take (r + 1)).sum) =
        [1, 2, 1, 2, 3, 2] ∧
      {l ∈ circle [1, 1, -1, 1, 1, -1] | Positive l} = {[1, 1, -1, 1, 1, -1]} ∧
      {j ∈ range 6 | Good [1, 1, -1, 1, 1, -1] j} = {0, 3}) ∧
    -- The circles divide the fifteen orders, and fifteen is not divisible by six.
    (#fourTwo = 15 ∧ ¬ 6 ∣ 15 ∧
      circles.biUnion id = fourTwo ∧
      (∀ C ∈ circles, ∀ D ∈ circles, C ≠ D → Disjoint C D) ∧
      #circles = 3 ∧ #{C ∈ circles | #C = 6} = 2 ∧ #{C ∈ circles | #C = 3} = 1) ∧
    -- The good orders on the circles.
    ((∀ C ∈ circles, #C = 6 → #{l ∈ C | Positive l} = 2) ∧
      (∀ C ∈ circles, #C = 3 → #{l ∈ C | Positive l} = 1) ∧
      (∀ C ∈ circles, 3 * #{l ∈ C | Positive l} = #C) ∧
      #{l ∈ fourTwo | Positive l} = 5) ∧
    -- The pairs of an order and a place.
    (#(fourTwo ×ˢ range 6) = 15 * 6 ∧
      #{c ∈ fourTwo ×ˢ range 6 | Good c.1 c.2} = 15 * 2) := by
  simp only [circles, show fourTwo = _ from words_eq (by decide) 4 2]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Arche.Lessons.Next.N7Moves.TwiceAhead
