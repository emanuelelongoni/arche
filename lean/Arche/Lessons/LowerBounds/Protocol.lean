import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# Protocols

The model of `logic.lower-bounds.protocol`: finite binary trees whose inner nodes belong to Alice
or to Bob, with labels at the leaves. The leaves of a protocol form a finite type, so that leaves
are counted and not only their labels.
-/

namespace Arche.Lessons.LowerBounds.Protocol

universe u v w

/-- A protocol on `X × Y` with labels in `Z`. The first child belongs to the bit `0` (`false`) and
the second child to the bit `1` (`true`). -/
inductive Prot (X : Type u) (Y : Type v) (Z : Type w) : Type (max u v w)
  | leaf (z : Z) : Prot X Y Z
  | alice (a : X → Bool) (p q : Prot X Y Z) : Prot X Y Z
  | bob (b : Y → Bool) (p q : Prot X Y Z) : Prot X Y Z

namespace Prot

variable {X X' : Type*} {Y Y' : Type*} {Z W : Type*}

/-- The leaves of a protocol. -/
def Leaf : Prot X Y Z → Type
  | leaf _ => Unit
  | alice _ p q => p.Leaf ⊕ q.Leaf
  | bob _ p q => p.Leaf ⊕ q.Leaf

instance instFintypeLeaf : (P : Prot X Y Z) → Fintype P.Leaf
  | leaf _ => inferInstanceAs (Fintype Unit)
  | alice _ p q =>
    letI := instFintypeLeaf p
    letI := instFintypeLeaf q
    inferInstanceAs (Fintype (p.Leaf ⊕ q.Leaf))
  | bob _ p q =>
    letI := instFintypeLeaf p
    letI := instFintypeLeaf q
    inferInstanceAs (Fintype (p.Leaf ⊕ q.Leaf))

/-- The label of a leaf. -/
def label : (P : Prot X Y Z) → P.Leaf → Z
  | leaf z => fun _ => z
  | alice _ p q => Sum.elim p.label q.label
  | bob _ p q => Sum.elim p.label q.label

/-- The leaf that the input `(x, y)` reaches. -/
def reach : (P : Prot X Y Z) → X → Y → P.Leaf
  | leaf _ => fun _ _ => ()
  | alice a p q => fun x y => if a x then Sum.inr (q.reach x y) else Sum.inl (p.reach x y)
  | bob b p q => fun x y => if b y then Sum.inr (q.reach x y) else Sum.inl (p.reach x y)

/-- The label of the leaf that the input `(x, y)` reaches. -/
def run (P : Prot X Y Z) (x : X) (y : Y) : Z := P.label (P.reach x y)

/-- The largest number of inner nodes on a path from the root to a leaf. -/
def cost : Prot X Y Z → ℕ
  | leaf _ => 0
  | alice _ p q => max p.cost q.cost + 1
  | bob _ p q => max p.cost q.cost + 1

/-- The protocol computes `f`. -/
def Computes (P : Prot X Y Z) (f : X → Y → Z) : Prop := ∀ x y, P.run x y = f x y

/-- The protocol solves the relation `R`. -/
def Solves (P : Prot X Y Z) (R : X → Y → Z → Prop) : Prop := ∀ x y, R x y (P.run x y)

@[simp] theorem run_leaf (z : Z) (x : X) (y : Y) : (leaf z : Prot X Y Z).run x y = z := rfl

@[simp] theorem run_alice (a : X → Bool) (p q : Prot X Y Z) (x : X) (y : Y) :
    (alice a p q).run x y = if a x then q.run x y else p.run x y := by
  by_cases h : a x = true <;> simp [run, reach, label, h]

@[simp] theorem run_bob (b : Y → Bool) (p q : Prot X Y Z) (x : X) (y : Y) :
    (bob b p q).run x y = if b y then q.run x y else p.run x y := by
  by_cases h : b y = true <;> simp [run, reach, label, h]

@[simp] theorem cost_leaf (z : Z) : (leaf z : Prot X Y Z).cost = 0 := rfl
@[simp] theorem cost_alice (a : X → Bool) (p q : Prot X Y Z) :
    (alice a p q).cost = max p.cost q.cost + 1 := rfl
@[simp] theorem cost_bob (b : Y → Bool) (p q : Prot X Y Z) :
    (bob b p q).cost = max p.cost q.cost + 1 := rfl

/-- Go on with the protocol `Q w` after a leaf with the label `w`. -/
def bind : Prot X Y W → (W → Prot X Y Z) → Prot X Y Z
  | leaf w, Q => Q w
  | alice a p q, Q => alice a (p.bind Q) (q.bind Q)
  | bob b p q, Q => bob b (p.bind Q) (q.bind Q)

@[simp] theorem run_bind (P : Prot X Y W) (Q : W → Prot X Y Z) (x : X) (y : Y) :
    (P.bind Q).run x y = (Q (P.run x y)).run x y := by
  induction P with
  | leaf w => rfl
  | alice a p q hp hq => by_cases h : a x = true <;> simp [bind, h, hp, hq]
  | bob b p q hp hq => by_cases h : b y = true <;> simp [bind, h, hp, hq]

theorem cost_bind (P : Prot X Y W) (Q : W → Prot X Y Z) {c : ℕ}
    (h : ∀ w, (Q w).cost = c) : (P.bind Q).cost = P.cost + c := by
  induction P with
  | leaf w => simp [bind, h]
  | alice a p q hp hq => simp only [bind, cost_alice, hp, hq]; omega
  | bob b p q hp hq => simp only [bind, cost_bob, hp, hq]; omega

/-- The same protocol for people who compute their inputs from other inputs. -/
def comap (g : X' → X) (h : Y' → Y) : Prot X Y Z → Prot X' Y' Z
  | leaf z => leaf z
  | alice a p q => alice (a ∘ g) (p.comap g h) (q.comap g h)
  | bob b p q => bob (b ∘ h) (p.comap g h) (q.comap g h)

@[simp] theorem run_comap (g : X' → X) (h : Y' → Y) (P : Prot X Y Z) (x : X') (y : Y') :
    (P.comap g h).run x y = P.run (g x) (h y) := by
  induction P with
  | leaf w => rfl
  | alice a p q hp hq => simp [comap, hp, hq]
  | bob b p q hp hq => simp [comap, hp, hq]

@[simp] theorem cost_comap (g : X' → X) (h : Y' → Y) (P : Prot X Y Z) :
    (P.comap g h).cost = P.cost := by
  induction P with
  | leaf w => rfl
  | alice a p q hp hq => simp [comap, hp, hq]
  | bob b p q hp hq => simp [comap, hp, hq]

/-- Alice sends a word of `k` bits. The label is the word. -/
def sendA : (k : ℕ) → (X → Fin k → Bool) → Prot X Y (Fin k → Bool)
  | 0, _ => leaf Fin.elim0
  | k + 1, e => alice (fun x => e x 0)
      ((sendA k fun x => Fin.tail (e x)).bind fun w => leaf (Fin.cons false w))
      ((sendA k fun x => Fin.tail (e x)).bind fun w => leaf (Fin.cons true w))

@[simp] theorem run_sendA (k : ℕ) (e : X → Fin k → Bool) (x : X) (y : Y) :
    (sendA k e : Prot X Y _).run x y = e x := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    by_cases h : e x 0 = true
    · simp only [sendA, run_alice, h, ite_true, run_bind, ih, run_leaf]
      rw [← h]; exact Fin.cons_self_tail (e x)
    · simp only [sendA, run_alice, h, run_bind, ih, run_leaf]
      rw [Bool.not_eq_true] at h
      simp only [Bool.false_eq_true, ite_false]
      rw [← h]; exact Fin.cons_self_tail (e x)

@[simp] theorem cost_sendA (k : ℕ) (e : X → Fin k → Bool) :
    (sendA k e : Prot X Y _).cost = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sendA, cost_alice]
    rw [cost_bind _ _ (c := 0) fun _ => rfl, cost_bind _ _ (c := 0) fun _ => rfl, ih]
    simp

/-- Bob sends a word of `k` bits. The label is the word. -/
def sendB : (k : ℕ) → (Y → Fin k → Bool) → Prot X Y (Fin k → Bool)
  | 0, _ => leaf Fin.elim0
  | k + 1, e => bob (fun y => e y 0)
      ((sendB k fun y => Fin.tail (e y)).bind fun w => leaf (Fin.cons false w))
      ((sendB k fun y => Fin.tail (e y)).bind fun w => leaf (Fin.cons true w))

@[simp] theorem run_sendB (k : ℕ) (e : Y → Fin k → Bool) (x : X) (y : Y) :
    (sendB k e : Prot X Y _).run x y = e y := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    by_cases h : e y 0 = true
    · simp only [sendB, run_bob, h, ite_true, run_bind, ih, run_leaf]
      rw [← h]; exact Fin.cons_self_tail (e y)
    · simp only [sendB, run_bob, h, run_bind, ih, run_leaf]
      rw [Bool.not_eq_true] at h
      simp only [Bool.false_eq_true, ite_false]
      rw [← h]; exact Fin.cons_self_tail (e y)

@[simp] theorem cost_sendB (k : ℕ) (e : Y → Fin k → Bool) :
    (sendB k e : Prot X Y _).cost = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sendB, cost_bob]
    rw [cost_bind _ _ (c := 0) fun _ => rfl, cost_bind _ _ (c := 0) fun _ => rfl, ih]
    simp

/-- Alice sends the word `e x`, and Bob answers with a bit that he computes from this word and
from `y`. -/
def answer (k : ℕ) (e : X → Fin k → Bool) (g : (Fin k → Bool) → Y → Bool) : Prot X Y Bool :=
  (sendA k e).bind fun w => bob (g w) (leaf false) (leaf true)

@[simp] theorem run_answer (k : ℕ) (e : X → Fin k → Bool) (g : (Fin k → Bool) → Y → Bool)
    (x : X) (y : Y) : (answer k e g).run x y = g (e x) y := by
  by_cases h : g (e x) y = true <;> simp [answer, h]

@[simp] theorem cost_answer (k : ℕ) (e : X → Fin k → Bool) (g : (Fin k → Bool) → Y → Bool) :
    (answer k e g).cost = k + 1 := by
  rw [answer, cost_bind _ _ (c := 1) fun _ => rfl, cost_sendA]

/-- If the inputs of Alice can be written with `k` bits, she sends her input and Bob sends the
value. The cost is `k + 1`. -/
theorem exists_send {k : ℕ} (e : X → Fin k → Bool) (he : Function.Injective e)
    (f : X → Y → Bool) : ∃ P : Prot X Y Bool, P.Computes f ∧ P.cost = k + 1 := by
  classical
  refine ⟨answer k e fun w y => decide (∃ x, e x = w ∧ f x y = true), fun x y => ?_,
    cost_answer _ _ _⟩
  rw [run_answer, Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨x', h, hf⟩
    rwa [he h] at hf
  · exact fun h => ⟨x, rfl, h⟩

end Prot

end Arche.Lessons.LowerBounds.Protocol
