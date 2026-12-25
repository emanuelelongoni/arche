import Arche.Lessons.Heights.Paving

set_option autoImplicit false

namespace Arche.Developments.WhichSignIsWrong.Claim3

open Arche.Lessons.Heights.Basic Arche.Lessons.Heights.Paving

/-!
Certificate for the claim `m3` of `dev.comb.heights.loops.which-sign-is-wrong`, stated in the section
"A yard with a missing stone".

`grid a b` is the graph of the corners `(i, j)` with `0 ≤ i ≤ a` and `0 ≤ j ≤ b`, and `around i j` is
the closed walk around the square with the lower left corner `(i, j)`, counterclockwise.
-/

variable {a b : ℕ} {A : Type*} [AddCommGroup A]

/-- The walk to the right from `(0, j)` to `(i, j)`. -/
def along (j : ℕ) (hj : j ≤ b) : (i : ℕ) → (hi : i ≤ a) →
    (grid a b).Walk (pt 0 j (by omega) hj) (pt i j hi hj)
  | 0, _ => .nil
  | i + 1, hi => (along j hj i (by omega)).append (.cons (right hi hj) .nil)

/-- The walk upwards from `(i, 0)` to `(i, j)`. -/
def upward (i : ℕ) (hi : i ≤ a) : (j : ℕ) → (hj : j ≤ b) →
    (grid a b).Walk (pt i 0 hi (by omega)) (pt i j hi hj)
  | 0, _ => .nil
  | j + 1, hj => (upward i hi j (by omega)).append (.cons (up hi hj) .nil)

/-- The walk once along the border, counterclockwise from `(0, 0)`: to the right below, upwards on
the right, to the left above, and downwards on the left. -/
def border (a b : ℕ) :
    (grid a b).Walk (pt 0 0 (by omega) (by omega)) (pt 0 0 (by omega) (by omega)) :=
  (along 0 (by omega) a le_rfl).append ((upward a le_rfl b le_rfl).append
    ((along b le_rfl a le_rfl).reverse.append (upward 0 (by omega) b le_rfl).reverse))

/-- The value on the step from `(i, j)` to `(i + 1, j)`, and `0` outside the grid. -/
def hor (d : Place a b → Place a b → A) (i j : ℕ) : A :=
  if h : i + 1 ≤ a ∧ j ≤ b then d (pt i j (by omega) h.2) (pt (i + 1) j h.1 h.2) else 0

/-- The value on the step from `(i, j)` to `(i, j + 1)`, and `0` outside the grid. -/
def ver (d : Place a b → Place a b → A) (i j : ℕ) : A :=
  if h : i ≤ a ∧ j + 1 ≤ b then d (pt i j h.1 (by omega)) (pt i (j + 1) h.1 h.2) else 0

theorem sum_along (d : Place a b → Place a b → A) (j : ℕ) (hj : j ≤ b) (i : ℕ) (hi : i ≤ a) :
    sum d (along j hj i hi) = ∑ k ∈ Finset.range i, hor d k j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [along, sum_append, ih, Finset.sum_range_succ, sum_cons, sum_nil, add_zero, hor,
      dite_eq_left ⟨hi, hj⟩]

theorem sum_upward (d : Place a b → Place a b → A) (i : ℕ) (hi : i ≤ a) (j : ℕ) (hj : j ≤ b) :
    sum d (upward i hi j hj) = ∑ k ∈ Finset.range j, ver d i k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [upward, sum_append, ih, Finset.sum_range_succ, sum_cons, sum_nil, add_zero, ver,
      dite_eq_left ⟨hi, hj⟩]

theorem sum_around {d : Place a b → Place a b → A} (hd : IsDiff (grid a b) d) (i j : ℕ)
    (hi : i + 1 ≤ a) (hj : j + 1 ≤ b) :
    sum d (around i j hi hj) =
      (hor d i j - hor d i (j + 1)) + (ver d (i + 1) j - ver d i j) := by
  rw [hor, hor, ver, ver, dite_eq_left ⟨hi, by omega⟩, dite_eq_left ⟨hi, hj⟩, dite_eq_left ⟨hi, hj⟩,
    dite_eq_left ⟨by omega, hj⟩]
  simp only [around, sum_cons, sum_nil]
  rw [hd _ _ (right hi hj), hd _ _ (up (by omega : i ≤ a) hj)]
  abel

/-- The sum along the border is the sum over all squares. -/
theorem sum_border {d : Place a b → Place a b → A} (hd : IsDiff (grid a b) d) :
    sum d (border a b) = ∑ i : Fin a, ∑ j : Fin b, sum d (around i.1 j.1 i.2 j.2) := by
  have squares : ∑ i : Fin a, ∑ j : Fin b, sum d (around i.1 j.1 i.2 j.2) =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        ((hor d i j - hor d i (j + 1)) + (ver d (i + 1) j - ver d i j)) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => sum_around hd _ _ _ _
  have h1 : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, (hor d i j - hor d i (j + 1)) =
      ∑ i ∈ Finset.range a, hor d i 0 - ∑ i ∈ Finset.range a, hor d i b := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_range_sub' _ _
  have h2 : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, (ver d (i + 1) j - ver d i j) =
      ∑ j ∈ Finset.range b, ver d a j - ∑ j ∈ Finset.range b, ver d 0 j := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_range_sub (fun i => ver d i j) _
  rw [squares]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, border, sum_append, sum_append, sum_append, sum_reverse hd, sum_reverse hd,
    sum_along, sum_along, sum_upward, sum_upward]
  abel

/-- The claim `m3`, for every rectangle of `a` times `b` squares and every abelian group. -/
theorem certificate (a b : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) {A : Type*} [AddCommGroup A]
    (d : Place a b → Place a b → A) (hd : IsDiff (grid a b) d) :
    sum d (border a b) = ∑ i : Fin a, ∑ j : Fin b, sum d (around i.1 j.1 i.2 j.2) ∧
    ((∀ i j hi hj, sum d (around (a := a) (b := b) i j hi hj) = 0) → sum d (border a b) = 0) := by
  refine ⟨sum_border hd, fun H => ?_⟩
  rw [sum_border hd]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => H _ _ _ _

end Arche.Developments.WhichSignIsWrong.Claim3
