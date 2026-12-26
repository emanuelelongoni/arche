import Arche.Lessons.Constructions.Fold
import Arche.Lessons.Next.N3Reach.SharedD

/-! Ruler, compass and one fold for two conditions: the definition fld.reach.fold. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.Fold

open Module EuclideanGeometry
open Arche.Straightedge Arche.Straightedge.Figure Arche.Lessons.Constructions.Fold

/-- fld.reach.fold, first part. The line `ℓ` is a crease for the points `P`, `Q` and the lines
`g : a x + b y + c = 0` and `h : a' x + b' y + c' = 0`: the mirror image of `P` at `ℓ` lies on `g`
and the mirror image of `Q` at `ℓ` lies on `h`. A line is an affine subspace of dimension 1. -/
def IsCrease (P : Plane) (a b c : ℝ) (Q : Plane) (a' b' c' : ℝ) (ℓ : AffineSubspace ℝ Plane) :
    Prop :=
  finrank ℝ ℓ.direction = 1 ∧ ∃ _ : Nonempty ℓ,
    L a b c (reflection ℓ P 0) (reflection ℓ P 1) ∧
    L a' b' c' (reflection ℓ Q 0) (reflection ℓ Q 1)

/-- fld.reach.fold, second part. The figures that can be drawn with finitely many moves, beginning
with the marks (0,0) and (1,0). The moves are those with ruler and compass, and the fold: if there
are only finitely many creases for two marks and two lines that are drawn, each crease may be
drawn. A line is given by its equations `p x + q y + r = 0`, a circle by its equation
`x² + y² + a x + b y + c = 0`. Lines with a common point are different if and only if `a f - b e ≠ 0`. -/
inductive Drawn : Figure → Prop
  | origin : Drawn (point 0 0)
  | unit : Drawn (point 1 0)
  | line {a b c u v s t : ℝ} : Drawn (point u v) → Drawn (point s t) → (u ≠ s ∨ v ≠ t) →
      (a ≠ 0 ∨ b ≠ 0) → L a b c u v → L a b c s t → Drawn (.line a b c)
  | circle {c u v s t : ℝ} : Drawn (point u v) → Drawn (point s t) → (u ≠ s ∨ v ≠ t) →
      Cc (-2*u) (-2*v) c s t → Drawn (.circle (-2*u) (-2*v) c)
  | ll {a b c e f g x y : ℝ} : Drawn (.line a b c) → Drawn (.line e f g) → a*f - b*e ≠ 0 →
      L a b c x y → L e f g x y → Drawn (point x y)
  | lc {a b c e f g x y : ℝ} : Drawn (.line a b c) → Drawn (.circle e f g) →
      L a b c x y → Cc e f g x y → Drawn (point x y)
  | cc {a b c e f g x y : ℝ} : Drawn (.circle a b c) → Drawn (.circle e f g) →
      (a ≠ e ∨ b ≠ f ∨ c ≠ g) → Cc a b c x y → Cc e f g x y → Drawn (point x y)
  | fold {x₀ y₀ x₁ y₁ a b c a' b' c' p q r : ℝ} {ℓ : AffineSubspace ℝ Plane} :
      Drawn (point x₀ y₀) → Drawn (point x₁ y₁) → Drawn (.line a b c) → Drawn (.line a' b' c') →
      {k | IsCrease !₂[x₀, y₀] a b c !₂[x₁, y₁] a' b' c' k}.Finite →
      IsCrease !₂[x₀, y₀] a b c !₂[x₁, y₁] a' b' c' ℓ →
      (p ≠ 0 ∨ q ≠ 0) → (∀ z : Plane, z ∈ ℓ ↔ L p q r (z 0) (z 1)) → Drawn (.line p q r)

/-- fld.reach.fold, third part. The number `z` can be reached with folds. -/
def Reached (z : ℝ) : Prop := Drawn (point z 0)

/-- The regular polygon with `n` sides can be drawn with folds. -/
def PolygonDrawn (n : ℕ) : Prop := Reached (Real.cos (2 * Real.pi / n))

theorem rules : SharedD.Rules Drawn :=
  ⟨.origin, .unit, .line, .circle, .ll, .lc, .cc⟩

/-- The numbers that can be reached with folds form a field. -/
def reached : FieldR := SharedD.field rules

theorem mem_reached {z : ℝ} : z ∈ reached ↔ Reached z := Iff.rfl

/-- Each drawn line has an equation: the two leading coefficients are not both 0. -/
theorem line_ne {a b c : ℝ} (h : Drawn (.line a b c)) : a ≠ 0 ∨ b ≠ 0 := by
  cases h with
  | line _ _ _ h => exact h
  | fold _ _ _ _ _ _ h => exact h

/-- A crease depends on the lines only, not on the choice of their equations. -/
theorem crease_scale {d d' : ℝ} (hd : d ≠ 0) (hd' : d' ≠ 0) (P Q : Plane) (a b c a' b' c' : ℝ)
    (ℓ : AffineSubspace ℝ Plane) :
    IsCrease P (d*a) (d*b) (d*c) Q (d'*a') (d'*b') (d'*c') ℓ ↔ IsCrease P a b c Q a' b' c' ℓ := by
  have key {d : ℝ} (hd : d ≠ 0) (a b c x y : ℝ) : L (d*a) (d*b) (d*c) x y ↔ L a b c x y := by
    unfold L
    rw [show d*a*x + d*b*y + d*c = d*(a*x + b*y + c) by ring, mul_eq_zero, or_iff_right hd]
  unfold IsCrease
  simp only [key hd, key hd']

end Arche.Lessons.Next.N3Reach.Fold
