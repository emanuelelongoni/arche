import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Horns as families of faces

The definitions of `cat.simplicial.set`: a horn of dimension `n + 1` at the corner `k` in a
simplicial set `X` is a family of `n`-simplices `y i`, one for each `i ≠ k`, whose faces agree:
`d_i y_j = d_{j-1} y_i` for `i < j`. A filler is an `(n+1)`-simplex with these faces.

An index `j > i` is written `j.succ` and `i` is written `i.castSucc` with `i ≤ j`. Then `d_{j-1}` is
`X.δ j`. In dimension `1` there is only one face and no condition.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.Horns

variable {X : SSet.{u}}

/-- The data of a horn `Λ_k[n+1] → X`: an `n`-simplex `y i` for each `i ≠ k`. -/
abbrev Faces (X : SSet.{u}) (n : ℕ) (k : Fin (n + 2)) := ∀ i : Fin (n + 2), i ≠ k → X _⦋n⦌

/-- The faces fit together: `d_i y_j = d_{j-1} y_i` for `i < j`, where the `j` of the atom is
`j.succ`. For horns of dimension `1` nothing is asked. -/
def IsHorn : ∀ {n : ℕ} {k : Fin (n + 2)}, Faces X n k → Prop
  | 0, _, _ => True
  | n + 1, k, y => ∀ (i j : Fin (n + 2)) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k), i ≤ j →
      X.δ i (y j.succ hj) = X.δ j (y i.castSucc hi)

/-- `x` is a filler of the horn `y`: `d_i x = y_i` for all `i ≠ k`. -/
def IsFiller {n : ℕ} {k : Fin (n + 2)} (y : Faces X n k) (x : X _⦋n + 1⦌) : Prop :=
  ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.δ i x = y i hi

/-- The horn at the corner `k` is inner if `0 < k < n + 1`. -/
def IsInner {n : ℕ} (k : Fin (n + 2)) : Prop := 0 < k ∧ k < Fin.last (n + 1)

/-- A Kan complex: every horn has a filler. -/
def IsKan (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)) (y : Faces X n k), IsHorn y → ∃ x, IsFiller y x

/-- Every inner horn has a filler. -/
def HasInnerFillers (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)) (y : Faces X n k), IsInner k → IsHorn y → ∃ x, IsFiller y x

/-- The faces of a simplex, except the `k`-th, form a horn, and the simplex is a filler of it. -/
theorem isHorn_faces {n : ℕ} (k : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    IsHorn (X := X) (k := k) (fun i _ => X.δ i x) := by
  cases n with
  | zero => trivial
  | succ n => exact fun i j _ _ hij => SSet.δ_comp_δ_apply hij x

/-- A horn that has a filler satisfies the compatibility condition, so the condition is necessary. -/
theorem isHorn_of_filler {n : ℕ} {k : Fin (n + 2)} {y : Faces X n k} {x : X _⦋n + 1⦌}
    (h : IsFiller y x) : IsHorn y := by
  have : y = fun i _ => X.δ i x := by
    funext i hi
    exact (h i hi).symm
  rw [this]
  exact isHorn_faces k x

end Arche.Lessons.SimplicialSets.Horns
