import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! Circuits with gates of any number of inputs, and the class `AC⁰`. -/

namespace Arche.Lessons.LowerBounds.WideCircuit

/-- An input: `n` bits. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- An entry that is put behind `m` entries: a variable, a constant, the negation of an earlier
entry, or a gate, which is the conjunction or the disjunction of a finite set of earlier
entries. -/
inductive Entry (n m : ℕ)
  | var (i : Fin n)
  | const (b : Bool)
  | neg (u : Fin m)
  | conj (U : Finset (Fin m))
  | disj (U : Finset (Fin m))

/-- A list of `m` entries, each of which refers only to earlier ones. An entry may be used any
number of times. A wide circuit is such a list with `m ≥ 1`. -/
inductive Wide (n : ℕ) : ℕ → Type
  | nil : Wide n 0
  | snoc {m : ℕ} (c : Wide n m) (e : Entry n m) : Wide n (m + 1)

variable {n m : ℕ}

/-- The value of an entry, from the values `v` of the earlier ones. -/
def Entry.val (x : Cube n) (v : Fin m → Bool) : Entry n m → Bool
  | .var i => x i
  | .const b => b
  | .neg u => !v u
  | .conj U => decide (∀ u ∈ U, v u = true)
  | .disj U => decide (∃ u ∈ U, v u = true)

/-- The depth of an entry, from the depths of the earlier ones. The supremum over the empty set
is `0`, so a gate without inputs has the depth `1`. -/
def Entry.depth (δ : Fin m → ℕ) : Entry n m → ℕ
  | .var _ => 0
  | .const _ => 0
  | .neg u => δ u
  | .conj U => U.sup δ + 1
  | .disj U => U.sup δ + 1

/-- Only conjunctions and disjunctions are counted. -/
def Entry.gates : Entry n m → ℕ
  | .var _ => 0
  | .const _ => 0
  | .neg _ => 0
  | .conj _ => 1
  | .disj _ => 1

/-- The values of all entries at the input `x`. -/
def Wide.val : {m : ℕ} → Wide n m → Cube n → Fin m → Bool
  | _, .nil, _ => Fin.elim0
  | _, .snoc c e, x => Fin.snoc (α := fun _ => Bool) (c.val x) (e.val x (c.val x))

/-- The depths of all entries. -/
def Wide.depths : {m : ℕ} → Wide n m → Fin m → ℕ
  | _, .nil => Fin.elim0
  | _, .snoc c e => Fin.snoc (α := fun _ => ℕ) c.depths (e.depth c.depths)

/-- The number of the gates. -/
def Wide.size : {m : ℕ} → Wide n m → ℕ
  | _, .nil => 0
  | _, .snoc c e => c.size + e.gates

/-- The depth of the circuit: the largest depth of an entry. -/
def Wide.depth (c : Wide n m) : ℕ := Finset.univ.sup c.depths

/-- The circuit computes the function given by its last entry. -/
def Wide.Computes (c : Wide n (m + 1)) (f : Cube n → Bool) : Prop :=
  ∀ x, c.val x (Fin.last m) = f x

/-- The functions `f n`, `n ≥ 1`, belong to `AC⁰`: a bounded depth and a size of at most `q(n)`
for a polynomial `q`. (The value of `f 0` plays no role.) -/
def InAC0 (f : (n : ℕ) → Cube n → Bool) : Prop :=
  ∃ (d : ℕ) (q : Polynomial ℝ), ∀ n : ℕ, 1 ≤ n →
    ∃ (m : ℕ) (c : Wide n (m + 1)), c.Computes (f n) ∧ c.depth ≤ d ∧ (c.size : ℝ) ≤ q.eval (n : ℝ)

/-- The number of ones. -/
def ones (x : Cube n) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- The parity: `1` if the number of ones is odd. -/
def parity (n : ℕ) (x : Cube n) : Bool := decide (Odd (ones x))

@[simp] theorem val_snoc_last (c : Wide n m) (e : Entry n m) (x : Cube n) :
    (c.snoc e).val x (Fin.last m) = e.val x (c.val x) := by simp [Wide.val]

@[simp] theorem val_snoc_castSucc (c : Wide n m) (e : Entry n m) (x : Cube n) (i : Fin m) :
    (c.snoc e).val x i.castSucc = c.val x i := by simp [Wide.val]

@[simp] theorem depths_snoc_last (c : Wide n m) (e : Entry n m) :
    (c.snoc e).depths (Fin.last m) = e.depth c.depths := by simp [Wide.depths]

@[simp] theorem depths_snoc_castSucc (c : Wide n m) (e : Entry n m) (i : Fin m) :
    (c.snoc e).depths i.castSucc = c.depths i := by simp [Wide.depths]

theorem depth_le_iff (c : Wide n m) (d : ℕ) : c.depth ≤ d ↔ ∀ i, c.depths i ≤ d := by
  simp [Wide.depth]

end Arche.Lessons.LowerBounds.WideCircuit
