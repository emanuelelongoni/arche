import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Grid
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Mesh
open Set
noncomputable section
open Grid

/-- Element stiffness paired with the hat values d,e,f. The right angle
is at b, so the two orthogonal edge differences are a-b and c-b.
The triangle area cancels the two inverse side lengths, leaving 1/2. -/
def tri (a b c d e f : ℝ) := ((a-b)*(d-e)+(c-b)*(f-e))/2

/-- The six triangles incident to node (i+1,j+1) of the SW-NE mesh.
In counterclockwise order the neighbours are E, NE, N, W, SW, S. -/
def row (v : Grid.Field) (i j : ℕ) :=
  let c := v (i+1) (j+1)
  let e := v (i+2) (j+1)
  let ne := v (i+2) (j+2)
  let n := v (i+1) (j+2)
  let w := v i (j+1)
  let sw := v i j
  let s := v (i+1) j
  tri c e ne 1 0 0 + tri ne n c 0 0 1 + tri n c w 0 1 0 +
  tri c w sw 1 0 0 + tri sw s c 0 0 1 + tri s c e 0 1 0

/-- Six contributions of area times the mean of the hat's vertex values. -/
def weight (m : ℕ) : ℝ := 6 * (1/(2*(m:ℝ)^2) * ((1+0+0)/3))

def FEM (m : ℕ) (v : Grid.Field) :=
  (∀ i ≤ m, v i 0 = 0 ∧ v i m = 0 ∧ v 0 i = 0 ∧ v m i = 0) ∧
  ∀ i < m-1, ∀ j < m-1, row v i j = weight m

def volume (m : ℕ) (v : Grid.Field) : ℝ :=
  ∑ i ∈ Finset.range (m-1), ∑ j ∈ Finset.range (m-1), v (i+1) (j+1) * weight m

lemma unitLoad (m : ℕ) : weight m = 1/(m:ℝ)^2 := by
  unfold weight
  rw [div_mul_eq_div_div_swap]; ring

lemma assemble (m : ℕ) (v : Grid.Field) : FEM m v ↔ Solves m v := by
  have r (i j : ℕ) : row v i j = 4*v (i+1) (j+1) - v i (j+1) - v (i+2) (j+1) -
      v (i+1) j - v (i+1) (j+2) := by unfold row tri; ring
  simp only [Solves,FEM,unitLoad,r]

lemma integral (m : ℕ) (v : Grid.Field) : volume m v = vol m v := by
  simp only [volume,vol,unitLoad,← Finset.sum_mul,div_eq_mul_inv,one_mul]
end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Mesh
