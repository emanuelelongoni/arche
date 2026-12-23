import Mathlib
namespace Arche.Lessons.Games.Solitaire
abbrev P := ℤ × ℤ
abbrev V := ZMod 2 × ZMod 2
def col (z : ℤ) : V :=
  if z % 3 = 0 then (1,0) else if z % 3 = 1 then (0,1) else (1,1)
def paint (b : Bool) (p : P) := col (p.1 + if b then p.2 else -p.2)

def line (p q r : P) : Prop :=
  (p.1 = q.1 ∧ q.1 = r.1 ∧
   ((q.2 = p.2+1 ∧ r.2 = q.2+1) ∨ (q.2 = p.2-1 ∧ r.2 = q.2-1))) ∨
  (p.2 = q.2 ∧ q.2 = r.2 ∧
   ((q.1 = p.1+1 ∧ r.1 = q.1+1) ∨ (q.1 = p.1-1 ∧ r.1 = q.1-1)))

lemma triple (x y z : ℤ) (h : (y=x+1 ∧ z=y+1) ∨ (y=x-1 ∧ z=y-1)) :
    col x + col y = col z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with e|e|e <;>
    unfold col <;> repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | decide

def score (b : Bool) (l : List P) := (l.map (paint b)).sum

inductive Move : List P → List P → Prop
| jump {s t u : List P} {p q r : P} (hs : s.Perm (p::q::u))
    (ht : t.Perm (r::u)) (h : line p q r) (free : r ∉ s) : Move s t

lemma invariant {s t : List P} (h : Move s t) (b : Bool) : score b s = score b t := by
  cases h with
  | @jump u p q r hs ht a _ =>
    have e : paint b p + paint b q = paint b r := by
      unfold paint
      apply triple
      cases b <;> simp <;> unfold line at a <;> omega
    unfold score
    rw [(hs.map _).sum_eq, (ht.map _).sum_eq]
    simp [← add_assoc, e]

-- Seven horizontal triples through the central columns, four vertical ones in the wings.
def board : List P :=
  [(-1,-3),
   (0,-3),
   (1,-3),
   (-1,-2),
   (0,-2),
   (1,-2),
   (-1,-1),
   (0,-1),
   (1,-1),
   (-1,0),
   (0,0),
   (1,0),
   (-1,1),
   (0,1),
   (1,1),
   (-1,2),
   (0,2),
   (1,2),
   (-1,3),
   (0,3),
   (1,3),
   (-3,-1),
   (-3,0),
   (-3,1),
   (-2,-1),
   (-2,0),
   (-2,1),
   (2,-1),
   (2,0),
   (2,1),
   (3,-1),
   (3,0),
   (3,1)]

def start := board.erase (0,0)

def legal (s t : List P) := Move s t ∧ ∀ x ∈ t, x ∈ board

lemma initial (b : Bool) : score b start = (1,0) := by
  have counts : ∀ b : Bool, ∀ c ∈ [0,1,2],
      (board.filter fun p => (p.1 + if b then p.2 else -p.2) % 3 == c).length = 11 := by decide
  have all : score b board = 0 := by cases b <;> decide
  have split : board.Perm ((0,0)::start) := (List.perm_cons_erase (by decide : (0,0) ∈ board))
  unfold score at *
  rw [(split.map _).sum_eq, List.map_cons,List.sum_cons] at all
  have center : paint b (0,0) = (1,0) := by cases b <;> decide
  rw [center] at all
  exact (eq_neg_of_add_eq_zero_right all).trans (by decide)

/-- comb.games.solitaire.proof. Both colour sums survive every jump. -/
theorem solitaire (p : P) (h : Relation.ReflTransGen legal start [p]) :
    p ∈ ([(0,0),(3,0),(-3,0),(0,3),(0,-3)] : List P) := by
  have hp : p ∈ board := by
    have bound : ∀ l, Relation.ReflTransGen legal start l → ∀ x ∈ l, x ∈ board := by
      intro l hl
      cases hl with
      | refl => exact fun _ hx => List.mem_of_mem_erase hx
      | tail _ a => exact a.2
    exact bound _ h p (by simp)
  have keep : ∀ l, Relation.ReflTransGen legal start l → ∀ b, score b l = (1,0) := by
    intro l hl
    induction hl with
    | refl => exact initial
    | tail _ a ih => intro b; rw [← invariant a.1, ih]
  have zero (b : Bool) : (p.1 + if b then p.2 else -p.2) % 3 = 0 := by
    have e := keep _ h b
    simp only [score, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, paint, col] at e
    by_contra hn
    rw [ite_eq_right hn] at e
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at e <;> split at e <;> exact absurd e (by decide)
  have plus := zero true
  have minus := zero false
  simp at plus minus
  have both : p.1 % 3 = 0 ∧ p.2 % 3 = 0 := by omega
  have check : ∀ q ∈ board, q.1 % 3 = 0 ∧ q.2 % 3 = 0 →
      q ∈ ([(0,0),(3,0),(-3,0),(0,3),(0,-3)] : List P) := by decide
  exact check p hp both
end Arche.Lessons.Games.Solitaire
