import Mathlib

namespace Arche.Lessons.Voting.Weights

inductive Party | A | B | C deriving DecidableEq
open Party

def votes : Party → ℕ
  | A => 3
  | B => 2
  | C => 1

def win (s : List Party) : ℕ := if 4 ≤ (s.map votes).sum then 1 else 0

def gain (p : Party) (order : List Party) : ℕ :=
  let s := order.takeWhile (· != p)
  win (p :: s) - win s

def orders : List (List Party) :=
  [[A,B,C],[A,C,B],[B,A,C],[B,C,A],[C,A,B],[C,B,A]]

lemma exhaustive (l : List Party) : l ∈ orders ↔ l.Perm [A,B,C] := by
  have h : orders.toFinset = ([A,B,C] : List Party).permutations'.toFinset := by decide +kernel
  rw [← List.mem_toFinset, h, List.mem_toFinset, List.mem_permutations']

def mean (p : Party) : ℚ := ((orders.map (gain p)).sum : ℚ) / orders.length

/-- x.comb.choices.weights.solution: all orders, marginal votes and their means. -/
theorem power :
    (∀ l, l ∈ orders ↔ l.Perm [A,B,C]) ∧ orders.Nodup ∧
    orders.map (gain A) = [0,0,1,1,1,1] ∧
    orders.map (gain B) = [1,0,0,0,0,0] ∧
    orders.map (gain C) = [0,1,0,0,0,0] ∧
    mean A = 2/3 ∧ mean B = 1/6 ∧ mean C = 1/6 := by
  have a : orders.map (gain A) = [0,0,1,1,1,1] := by decide
  have b : orders.map (gain B) = [1,0,0,0,0,0] := by decide
  have c : orders.map (gain C) = [0,1,0,0,0,0] := by decide
  refine ⟨exhaustive, by decide, a,b,c, ?_⟩
  have six : orders.length = 6 := rfl
  unfold mean
  rw [a,b,c,six]
  norm_num


end Arche.Lessons.Voting.Weights
