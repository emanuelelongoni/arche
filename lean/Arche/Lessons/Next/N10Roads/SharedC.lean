import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Closed polygons in `ℝ³`, their outer angles, and what it means that a polygon is not knotted.
The corners are `p i` with `i` in `ZMod n`, so that `p n = p 0`. -/

namespace Arche.Lessons.Next.N10Roads.SharedC
open Set
open scoped RealInnerProductSpace
noncomputable section

/-- The space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The outer angle at the corner `p i`. -/
def turn (p : ZMod n → E3) (i : ZMod n) : ℝ :=
  InnerProductGeometry.angle (p i - p (i-1)) (p (i+1) - p i)

/-- The sum `K` of the outer angles. -/
def K [NeZero n] (p : ZMod n → E3) : ℝ := ∑ i, turn p i

/-- `e` is not perpendicular to any side. -/
def Generic (p : ZMod n → E3) (e : E3) : Prop := ∀ i, ⟪p (i+1) - p i, e⟫ ≠ 0

/-- `p i` is higher in the direction `e` than both neighbours. -/
def Summit (p : ZMod n → E3) (e : E3) (i : ZMod n) : Prop :=
  ⟪p (i-1), e⟫ < ⟪p i, e⟫ ∧ ⟪p (i+1), e⟫ < ⟪p i, e⟫

/-- The number of summits in the direction `e`. -/
def mu (p : ZMod n → E3) (e : E3) : ℕ := Nat.card {i // Summit p e i}

/-- The side from `p i` to `p (i+1)`. -/
def side (p : ZMod n → E3) (i : ZMod n) : Set E3 := segment ℝ (p i) (p (i+1))

/-- The polygon as a set. -/
def poly (p : ZMod n → E3) : Set E3 := ⋃ i, side p i

/-- A closed polygon without crossings: at least three sides, and two different sides meet only in a
common corner of neighbouring sides. -/
structure Simple (p : ZMod n → E3) : Prop where
  three : 3 ≤ n
  ne : ∀ i, p (i+1) ≠ p i
  meet : ∀ i j, i ≠ j → ∀ x ∈ side p i, x ∈ side p j →
    (j = i+1 ∧ x = p (i+1)) ∨ (i = j+1 ∧ x = p (j+1))

/-- The border of a square in a plane, with the corners `c, c+u, c+u+v, c+v`. -/
def SquareBorder (Q : Set E3) : Prop :=
  ∃ c u v : E3, u ≠ 0 ∧ ‖u‖ = ‖v‖ ∧ ⟪u, v⟫ = 0 ∧
    Q = segment ℝ c (c+u) ∪ segment ℝ (c+u) (c+u+v) ∪ segment ℝ (c+u+v) (c+v) ∪ segment ℝ (c+v) c

/-- `P` is not knotted: a continuous family of homeomorphisms of `ℝ³` begins with the identity and
ends with one that carries `P` to the border of a square. -/
def Unknotted (P : Set E3) : Prop :=
  ∃ H : E3 × unitInterval → E3, Continuous H ∧ (∀ t, ∃ φ : E3 ≃ₜ E3, ∀ x, H (x, t) = φ x) ∧
    (∀ x, H (x, 0) = x) ∧ SquareBorder ((fun x => H (x, 1)) '' P)

end
end Arche.Lessons.Next.N10Roads.SharedC
