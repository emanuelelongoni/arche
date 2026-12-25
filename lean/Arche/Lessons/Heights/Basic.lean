import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Differences along edges, and heights

The definitions of `comb.heights.differences`: differences on a graph `G` with values in an abelian
group `A`, their sums along walks, and what it means that they come from heights.
A function `d : V → V → A` stands for the differences; only its values at neighbours matter.
-/

namespace Arche.Lessons.Heights.Basic

variable {V : Type*} {G : SimpleGraph V} {A : Type*} [AddCommGroup A]

/-- `d` gives differences on `G`: the way back has the opposite value. -/
def IsDiff (G : SimpleGraph V) (d : V → V → A) : Prop :=
  ∀ x y, G.Adj x y → d y x = -d x y

/-- The sum of `d` along a walk. -/
def sum (d : V → V → A) : {x y : V} → G.Walk x y → A
  | _, _, .nil => 0
  | x, _, .cons (v := v) _ p => d x v + sum d p

/-- `d` comes from heights: some `h` has the differences `d` on all edges. -/
def FromHeights (G : SimpleGraph V) (d : V → V → A) : Prop :=
  ∃ h : V → A, ∀ x y, G.Adj x y → d x y = h y - h x

variable {d : V → V → A} {x y z : V}

@[simp] theorem sum_nil : sum d (.nil : G.Walk x x) = 0 := rfl

@[simp] theorem sum_cons (e : G.Adj x y) (p : G.Walk y z) :
    sum d (.cons e p) = d x y + sum d p := rfl

/-- If one walk is continued by another, the sums are added. -/
@[simp] theorem sum_append (p : G.Walk x y) (q : G.Walk y z) :
    sum d (p.append q) = sum d p + sum d q := by
  induction p with
  | nil => simp
  | cons e p ih => simp [ih, add_assoc]

/-- If a walk is read backwards, the sum changes its sign. -/
theorem sum_reverse (hd : IsDiff G d) (p : G.Walk x y) : sum d p.reverse = -sum d p := by
  induction p with
  | nil => simp
  | cons e p ih => simp [ih, hd _ _ e]

/-- Heights have differences. -/
theorem isDiff_of_heights (G : SimpleGraph V) (h : V → A) : IsDiff G fun x y => h y - h x :=
  fun x y _ => (neg_sub (h y) (h x)).symm

/-- Whatever comes from heights are differences. -/
theorem FromHeights.isDiff (H : FromHeights G d) : IsDiff G d := by
  obtain ⟨h, hh⟩ := H
  intro x y e
  rw [hh x y e, hh y x e.symm, neg_sub]

/-- For differences of heights everything between cancels. -/
theorem sum_of_heights {h : V → A} (H : ∀ x y, G.Adj x y → d x y = h y - h x)
    (p : G.Walk x y) : sum d p = h y - h x := by
  induction p with
  | nil => simp
  | cons e p ih => rw [sum_cons, ih, H _ _ e]; abel

/-- The sum depends only on the values of `d` at neighbours. -/
theorem sum_congr {d' : V → V → A} (H : ∀ x y, G.Adj x y → d x y = d' x y)
    (p : G.Walk x y) : sum d p = sum d' p := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [sum_cons, sum_cons, ih, H _ _ e]

/-- Sums of a sum of differences. -/
theorem sum_add (d d' : V → V → A) (p : G.Walk x y) :
    sum (fun x y => d x y + d' x y) p = sum d p + sum d' p := by
  induction p with
  | nil => simp
  | cons e p ih => rw [sum_cons, sum_cons, sum_cons, ih]; abel

/-- Sums of a difference of differences. -/
theorem sum_sub (d d' : V → V → A) (p : G.Walk x y) :
    sum (fun x y => d x y - d' x y) p = sum d p - sum d' p := by
  induction p with
  | nil => simp
  | cons e p ih => rw [sum_cons, sum_cons, sum_cons, ih]; abel

end Arche.Lessons.Heights.Basic
