import Arche.Lessons.Heights.Shared
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic

/-!
# A paved yard, and a yard with one stone missing

The proof of `comb.heights.paving`. The heights are the sums along the lowest row and then upwards,
the horizontal edges are checked row by row, and one missing square is repaired by differences that
are `1` across a line from its middle to the right.
-/

namespace Arche.Lessons.Heights.Paving

open Arche.Lessons.Heights.Basic Arche.Lessons.Heights.Shared

variable {a b : ℕ} {A : Type*} [AddCommGroup A]

/-- The vertices of the grid: pairs `(i, j)` with `0 ≤ i ≤ a` and `0 ≤ j ≤ b`. -/
abbrev Place (a b : ℕ) := {v : ℕ × ℕ // v.1 ≤ a ∧ v.2 ≤ b}

/-- The grid: neighbours agree in one place and differ by `1` in the other. -/
def grid (a b : ℕ) : SimpleGraph (Place a b) where
  Adj x y := (x.1.1 = y.1.1 ∧ (x.1.2 + 1 = y.1.2 ∨ y.1.2 + 1 = x.1.2)) ∨
    (x.1.2 = y.1.2 ∧ (x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1))
  symm := ⟨fun x y h => by omega⟩
  loopless := ⟨fun x h => by omega⟩

/-- The vertex `(i, j)`. -/
abbrev pt (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) : Place a b := ⟨(i, j), hi, hj⟩

lemma right {i j : ℕ} (hi : i + 1 ≤ a) (hj : j ≤ b) :
    (grid a b).Adj (pt i j (by omega) hj) (pt (i + 1) j hi hj) := by simp [grid]

lemma up {i j : ℕ} (hi : i ≤ a) (hj : j + 1 ≤ b) :
    (grid a b).Adj (pt i j hi (by omega)) (pt i (j + 1) hi hj) := by simp [grid]

/-- The closed walk around the square with the lower left corner `(i, j)`:
`(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1), (i, j)`. -/
def around (i j : ℕ) (hi : i + 1 ≤ a) (hj : j + 1 ≤ b) :
    (grid a b).Walk (pt i j (by omega) (by omega)) (pt i j (by omega) (by omega)) :=
  .cons (right hi (by omega)) (.cons (up hi hj) (.cons (right hi hj).symm
    (.cons (up (by omega) hj).symm .nil)))

/-- The walk from `(0, 0)` to `(i, 0)` in the lowest row. -/
def row : (i : ℕ) → (hi : i ≤ a) →
    (grid a b).Walk (pt 0 0 (by omega) (by omega)) (pt i 0 hi (by omega))
  | 0, _ => .nil
  | i + 1, hi => (row i (by omega)).append (.cons (right hi (by omega)) .nil)

/-- The walk from `(0, 0)` in the lowest row to `(i, 0)` and then upwards to `(i, j)`. -/
def way (i : ℕ) (hi : i ≤ a) : (j : ℕ) → (hj : j ≤ b) →
    (grid a b).Walk (pt 0 0 (by omega) (by omega)) (pt i j hi hj)
  | 0, _ => row i hi
  | j + 1, hj => (way i hi j (by omega)).append (.cons (up hi hj) .nil)

/-- Step 1: if the sum around every square is `0`, then `d` comes from heights. -/
lemma paved {d : Place a b → Place a b → A} (hd : IsDiff (grid a b) d)
    (H : ∀ i j hi hj, sum d (around (a := a) (b := b) i j hi hj) = 0) :
    FromHeights (grid a b) d := by
  let h : Place a b → A := fun v => sum d (way v.1.1 v.2.1 v.1.2 v.2.2)
  -- right on the vertical edges
  have vert : ∀ i j (hi : i ≤ a) (hj : j + 1 ≤ b),
      d (pt i j hi (by omega)) (pt i (j + 1) hi hj) =
        h (pt i (j + 1) hi hj) - h (pt i j hi (by omega)) := by
    intro i j hi hj
    simp [h, way]
  -- right on the horizontal edges, row by row
  have hor : ∀ j i (hi : i + 1 ≤ a) (hj : j ≤ b),
      d (pt i j (by omega) hj) (pt (i + 1) j hi hj) =
        h (pt (i + 1) j hi hj) - h (pt i j (by omega) hj) := by
    intro j
    induction j with
    | zero => intro i hi hj; simp [h, way, row]
    | succ j ih =>
      intro i hi hj
      have s := H i j hi hj
      simp only [around, sum_cons, sum_nil] at s
      rw [ih i hi (by omega), vert (i + 1) j hi hj, hd _ _ (right hi hj),
        hd _ _ (up (by omega : i ≤ a) hj), vert i j (by omega) hj] at s
      rw [← sub_eq_zero, ← neg_eq_zero, ← s]
      abel
  refine ⟨h, ?_⟩
  rintro ⟨⟨i, j⟩, hi, hj⟩ ⟨⟨i', j'⟩, hi', hj'⟩ e
  have back : ∀ x y, (grid a b).Adj x y → d x y = h y - h x → d y x = h x - h y := by
    intro x y e t
    rw [hd x y e, t, neg_sub]
  simp only [grid] at e hi hj hi' hj'
  rcases e with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact vert _ _ hi hj'
  · exact back _ _ (up hi hj) (vert _ _ hi hj)
  · exact hor _ _ hi' hj
  · exact back _ _ (right hi hj) (hor _ _ hi hj)

/-- The step from `x` to `y` meets the line that goes from the middle `(p + 1/2, q + 1/2)` of the
square with the lower left corner `(p, q)` to the right. -/
def Meets (p q : ℕ) (x y : Place a b) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ (p : ℚ) + 1 / 2 ≤ (1 - t) * x.1.1 + t * y.1.1 ∧
    (1 - t) * x.1.2 + t * y.1.2 = (q : ℚ) + 1 / 2

open Classical in
/-- The number `w(W)`: how often the walk crosses the line upwards, minus how often it crosses it
downwards. -/
noncomputable def w (p q : ℕ) {x y : Place a b} (W : (grid a b).Walk x y) : ℤ :=
  (W.darts.countP fun e => Meets p q e.fst e.snd ∧ e.fst.1.2 < e.snd.1.2 : ℕ) -
    (W.darts.countP fun e => Meets p q e.fst e.snd ∧ e.snd.1.2 < e.fst.1.2 : ℕ)

/-- The differences `e`: `1` from `(i, q)` to `(i, q + 1)` for `i > p`, `-1` for the way back, and
`0` on all other edges. -/
def jump (p q : ℕ) (x y : Place a b) : ℤ :=
  if p < x.1.1 ∧ x.1.1 = y.1.1 ∧ x.1.2 = q ∧ y.1.2 = q + 1 then 1
  else if p < x.1.1 ∧ x.1.1 = y.1.1 ∧ y.1.2 = q ∧ x.1.2 = q + 1 then -1 else 0

lemma jump_isDiff (p q : ℕ) : IsDiff (grid a b) (jump p q) := by
  intro x y _
  unfold jump
  split_ifs <;> first | rfl | omega

/-- The edges with `i > p` between the rows `q` and `q + 1` are exactly those that the line
crosses. -/
lemma meets_iff {p q : ℕ} {x y : Place a b} (e : (grid a b).Adj x y) :
    Meets p q x y ↔ p < x.1.1 ∧ x.1.1 = y.1.1 ∧
      ((x.1.2 = q ∧ y.1.2 = q + 1) ∨ (y.1.2 = q ∧ x.1.2 = q + 1)) := by
  obtain ⟨⟨i, j⟩, hi, hj⟩ := x
  obtain ⟨⟨i', j'⟩, hi', hj'⟩ := y
  simp only [grid, Meets] at e ⊢
  constructor
  · rintro ⟨t, t0, t1, l, m⟩
    rcases e with ⟨rfl, rfl | rfl⟩ | ⟨rfl, _⟩
    · push_cast at l m
      have h1 : (p : ℚ) < i := by linarith
      have h2 : (j : ℚ) < q + 1 := by linarith
      have h3 : (q : ℚ) < j + 1 := by linarith
      norm_cast at h1 h2 h3
      omega
    · push_cast at l m
      have h1 : (p : ℚ) < i := by linarith
      have h2 : (j' : ℚ) < q + 1 := by linarith
      have h3 : (q : ℚ) < j' + 1 := by linarith
      norm_cast at h1 h2 h3
      omega
    · -- a horizontal step stays at an integral height
      have h : (2 * j : ℚ) = 2 * q + 1 := by linarith
      norm_cast at h
      omega
  · rintro ⟨h, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    · have h' : (p : ℚ) + 1 ≤ i := by exact_mod_cast h
      refine ⟨1 / 2, by norm_num, by norm_num, by linarith, ?_⟩
      push_cast
      ring

/-- Step 2, the claim on walks: the sum of `e` along `W` is `w(W)`. -/
lemma jump_walk (p q : ℕ) {x y : Place a b} (W : (grid a b).Walk x y) :
    sum (jump p q) W = w p q W := by
  induction W with
  | nil => simp [w]
  | @cons x y z e W ih =>
    rw [sum_cons, ih]
    simp only [w, SimpleGraph.Walk.darts_cons, List.countP_cons, meets_iff e, decide_eq_true_eq]
    unfold jump
    split_ifs <;> omega

/-- Step 2, the claim on squares: the sum of `e` is `1` around `Q` and `0` around every other
square. -/
lemma jump_around (p q i j : ℕ) (hi : i + 1 ≤ a) (hj : j + 1 ≤ b) :
    sum (jump p q) (around (a := a) (b := b) i j hi hj) = if i = p ∧ j = q then 1 else 0 := by
  simp only [around, sum_cons, sum_nil, jump]
  rcases Nat.lt_trichotomy i p with h | rfl | h <;>
    rcases Nat.lt_trichotomy j q with h' | rfl | h' <;> split_ifs <;> first | omega | (simp_all; done) | (simp_all; omega)

/-- `comb.heights.paving.proof`: (a) sums `0` around all squares, (b) all squares but one, (c) every
value occurs. The square `Q` has the lower left corner `(p, q)`. -/
theorem paving (a b : ℕ) (A : Type*) [AddCommGroup A] :
    (∀ d : Place a b → Place a b → A, IsDiff (grid a b) d →
      (∀ i j hi hj, sum d (around (a := a) (b := b) i j hi hj) = 0) → FromHeights (grid a b) d) ∧
    (∀ d : Place a b → Place a b → A, IsDiff (grid a b) d →
      ∀ (p q : ℕ) (hp : p + 1 ≤ a) (hq : q + 1 ≤ b) (s : A),
      (∀ i j hi hj, (i, j) ≠ (p, q) → sum d (around (a := a) (b := b) i j hi hj) = 0) →
      sum d (around p q hp hq) = s →
        (∀ (x : Place a b) (W : (grid a b).Walk x x), sum d W = w p q W • s) ∧
        (FromHeights (grid a b) d ↔ s = 0)) ∧
    (∀ (p q : ℕ) (hp : p + 1 ≤ a) (hq : q + 1 ≤ b) (s : A),
      ∃ d : Place a b → Place a b → A, IsDiff (grid a b) d ∧
        (∀ i j hi hj, (i, j) ≠ (p, q) → sum d (around (a := a) (b := b) i j hi hj) = 0) ∧
        sum d (around p q hp hq) = s) := by
  refine ⟨fun d hd => paved hd, ?_, ?_⟩
  · intro d hd p q hp hq s H hs
    -- Step 3: `d - e s` has the sum `0` around every square, so it comes from heights
    have key : FromHeights (grid a b) fun x y => d x y - jump p q x y • s := by
      refine paved ?_ ?_
      · intro x y e
        simp only [hd x y e, jump_isDiff p q x y e, neg_smul]
        abel
      · intro i j hi hj
        rw [sum_sub, sum_smul, jump_around]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          rw [hs, one_smul, sub_self]
        · rw [H i j hi hj (by simpa using h), zero_smul, sub_zero]
    have walks : ∀ (x : Place a b) (W : (grid a b).Walk x x), sum d W = w p q W • s := by
      intro x W
      obtain ⟨h, hh⟩ := key
      have t := sum_of_heights hh W
      rwa [sum_sub, sum_smul, jump_walk, sub_self, sub_eq_zero] at t
    refine ⟨walks, ?_, ?_⟩
    · rintro ⟨h, hh⟩
      rw [← hs, sum_of_heights hh, sub_self]
    · intro s0
      refine paved hd fun i j hi hj => ?_
      rw [walks, s0, smul_zero]
  · -- Step 4
    intro p q hp hq s
    refine ⟨fun x y => jump p q x y • s, ?_, ?_, ?_⟩
    · intro x y e
      simp only [jump_isDiff p q x y e, neg_smul]
    · intro i j hi hj h
      rw [sum_smul, jump_around, ite_eq_right (by simpa using h), zero_smul]
    · rw [sum_smul, jump_around, ite_eq_left ⟨rfl, rfl⟩, one_smul]

end Arche.Lessons.Heights.Paving
