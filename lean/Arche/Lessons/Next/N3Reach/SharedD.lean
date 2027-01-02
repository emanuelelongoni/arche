import Arche.Lessons.Straightedge

/-! Ruler and compass with more marks or more moves. The arithmetic of fld.draw.arithmetic for every
collection of figures that contains the marks (0,0) and (1,0) and is closed under the moves. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.SharedD

open Arche.Straightedge Arche.Straightedge.Figure

/-- A collection of figures that contains the two first marks and is closed under the moves with
ruler and compass: the line through two different marks, the circle around a mark through another
one, the common points of two different figures. A line is given by any of its equations
`a x + b y + c = 0`, a circle by its equation `x² + y² + a x + b y + c = 0`. -/
structure Rules (D : Figure → Prop) : Prop where
  origin : D (point 0 0)
  unit : D (point 1 0)
  line {a b c u v s t : ℝ} : D (point u v) → D (point s t) → (u ≠ s ∨ v ≠ t) →
    (a ≠ 0 ∨ b ≠ 0) → L a b c u v → L a b c s t → D (.line a b c)
  circle {c u v s t : ℝ} : D (point u v) → D (point s t) → (u ≠ s ∨ v ≠ t) →
    Cc (-2*u) (-2*v) c s t → D (.circle (-2*u) (-2*v) c)
  ll {a b c e f g x y : ℝ} : D (.line a b c) → D (.line e f g) → a*f - b*e ≠ 0 →
    L a b c x y → L e f g x y → D (point x y)
  lc {a b c e f g x y : ℝ} : D (.line a b c) → D (.circle e f g) →
    L a b c x y → Cc e f g x y → D (point x y)
  cc {a b c e f g x y : ℝ} : D (.circle a b c) → D (.circle e f g) →
    (a ≠ e ∨ b ≠ f ∨ c ≠ g) → Cc a b c x y → Cc e f g x y → D (point x y)

/-- Exchange the two coordinates. -/
def swap : Figure → Figure
  | .point x y => .point y x
  | .line a b c => .line b a c
  | .circle a b c => .circle b a c

namespace Rules
variable {D : Figure → Prop} (R : Rules D) {x y u s : ℝ}
include R

theorem baseline : D (.line 0 1 0) :=
  R.line R.origin R.unit (by simp) (by simp) (by norm_num [L]) (by norm_num [L])

theorem reflect (m : D (point u 0)) (n : D (point s 0)) : D (point (2*u-s) 0) := by
  by_cases h : u = s
  · subst h; rwa [show 2*u-u = u by ring]
  exact R.lc R.baseline (R.circle (c := 2*u*s - s^2) m n (.inl h) (by unfold Cc; ring))
    (by unfold L; ring) (by unfold Cc; ring)

theorem bisect (m : D (point u 0)) (n : D (point s 0)) (ne : u ≠ s) :
    D (.line 1 0 (-((u+s)/2))) := by
  have left := R.circle (c := 2*u*s - s^2) m n (.inl ne) (by unfold Cc; ring)
  have right := R.circle (c := 2*s*u - u^2) n m (.inl ne.symm) (by unfold Cc; ring)
  let d := Real.sqrt (3*(s-u)^2/4)
  have hd : d^2 = 3*(s-u)^2/4 := Real.sq_sqrt (by positivity)
  have pos : 0 < d := Real.sqrt_pos.mpr (by have := sub_ne_zero.mpr ne.symm; positivity)
  have marks (y : ℝ) (hy : y^2 = 3*(s-u)^2/4) : D (point ((u+s)/2) y) := by
    apply R.cc left right (.inl (by intro h; apply ne; linarith)) <;>
      unfold Cc <;> linear_combination hy
  exact R.line (marks d hd) (marks (-d) (by rwa [neg_sq])) (.inr (by linarith))
    (by simp) (by unfold L; ring) (by unfold L; ring)

theorem half (m : D (point u 0)) : D (point (u/2) 0) := by
  by_cases h : u = 0
  · rw [h, zero_div]; exact R.origin
  exact R.ll (R.bisect m R.origin h) R.baseline (by norm_num) (by unfold L; ring)
    (by unfold L; ring)

theorem subtract (m : D (point u 0)) (n : D (point s 0)) : D (point (u-s) 0) := by
  simpa only [show 2*(u/2) = u by ring] using R.reflect (R.half m) n

/-- The vertical line through a mark on the first axis. -/
theorem column (m : D (point u 0)) : D (.line 1 0 (-u)) := by
  have a := R.subtract m R.unit
  have b := R.reflect m a
  convert R.bisect a b (by intro h; linarith) using 2
  ring

theorem upright : D (.line 1 0 0) := by simpa using R.column R.origin

theorem transfer (x : ℝ) : D (point x 0) ↔ D (point 0 x) := by
  by_cases h : x = 0
  · rw [h]
  constructor
  · intro m
    exact R.lc R.upright (R.circle (c := -(x^2)) R.origin m (.inl (Ne.symm h))
      (by unfold Cc; ring)) (by unfold L; ring) (by unfold Cc; ring)
  · intro m
    exact R.lc R.baseline (R.circle (c := -(x^2)) R.origin m (.inr (Ne.symm h))
      (by unfold Cc; ring)) (by unfold L; ring) (by unfold Cc; ring)

/-- The moves are symmetric in the two coordinates. -/
theorem swapped : Rules (fun f => D (swap f)) where
  origin := R.origin
  unit := (R.transfer 1).mp R.unit
  line m n d e p q := R.line m n d.symm e.symm (by unfold L at *; linarith)
    (by unfold L at *; linarith)
  circle m n d p := R.circle m n d.symm (by unfold Cc at *; linarith)
  ll m n d p q := R.ll m n (fun h => d (by linarith)) (by unfold L at *; linarith)
    (by unfold L at *; linarith)
  lc m n p q := R.lc m n (by unfold L at *; linarith) (by unfold Cc at *; linarith)
  cc m n d p q := R.cc m n (by tauto) (by unfold Cc at *; linarith) (by unfold Cc at *; linarith)

/-- The horizontal line at a given height. -/
theorem row (m : D (point u 0)) : D (.line 0 1 (-u)) :=
  R.swapped.column ((R.transfer u).mp m)

/-- A point can be marked if its coordinates can. -/
theorem mark (m : D (point x 0)) (n : D (point y 0)) : D (point x y) :=
  R.ll (R.column m) (R.row n) (by norm_num) (by unfold L; ring) (by unfold L; ring)

/-- Read off the second coordinate of a mark. -/
theorem height (hx : D (point x 0)) (m : D (point x y)) : D (point y 0) := by
  by_cases h : y = 0
  · rw [h]; exact R.origin
  -- the circle around (x,0) through (x,y) meets the first axis at x + y
  have e := R.lc (x := x + y) (y := 0) R.baseline
    (R.circle (c := x^2 - y^2) hx m (.inr (Ne.symm h)) (by unfold Cc; ring))
    (by unfold L; ring) (by unfold Cc; ring)
  simpa using R.subtract e hx

theorem divide (m : D (point u 0)) (n : D (point s 0)) : D (point (u/s) 0) := by
  by_cases h : s = 0
  · rw [h, div_zero]; exact R.origin
  have slant : D (.line u s (-u*s)) :=
    R.line n ((R.transfer _).mp m) (.inl h) (.inr h) (by unfold L; ring) (by unfold L; ring)
  have atOne : D (point 1 (u-u/s)) :=
    R.ll (R.column R.unit) slant (by simpa) (by unfold L; ring) (by unfold L; field_simp; ring)
  simpa using R.subtract m (R.height R.unit atOne)

theorem times (m : D (point u 0)) (n : D (point s 0)) : D (point (u*s) 0) := by
  simpa using R.divide m (R.divide R.unit n)

theorem root (h : D (point (x^2) 0)) : D (point x 0) := by
  by_cases h1 : x^2 = -1
  · nlinarith [sq_nonneg x]
  have m : D (point ((1-x^2)/2) 0) := R.half (R.subtract R.unit h)
  have a := R.circle (c := -(x^2)) m R.unit (.inl (by intro e; apply h1; linarith))
    (by unfold Cc; ring)
  exact (R.transfer _).mpr (R.lc R.upright a (by unfold L; ring) (by unfold Cc; ring))

end Rules

/-- The numbers `z` for which `(z,0)` belongs to the collection form a field. -/
def field {D : Figure → Prop} (R : Rules D) : FieldR :=
  Subfield.toIntermediateField
    { carrier := {x | D (point x 0)}
      zero_mem' := R.origin
      one_mem' := R.unit
      add_mem' := fun m n => by simpa using R.subtract m (R.subtract R.origin n)
      mul_mem' := R.times
      neg_mem' := fun m => by simpa using R.subtract R.origin m
      inv_mem' := fun _ m => by simpa using R.divide R.unit m } (fun q => by simp)

theorem mem_field {D : Figure → Prop} (R : Rules D) {x : ℝ} :
    x ∈ field R ↔ D (point x 0) := Iff.rfl

theorem closed {D : Figure → Prop} (R : Rules D) : Closed (field R) := fun _ => R.root

end Arche.Lessons.Next.N3Reach.SharedD
