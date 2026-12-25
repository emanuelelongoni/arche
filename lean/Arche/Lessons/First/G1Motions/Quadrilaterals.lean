import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Four sides do not determine a quadrilateral

The Euclidean plane is Mathlib's `EuclideanSpace ℝ (Fin 2)`, the pairs of real numbers with the
distance `√((x - x')² + (y - y')²)`.
-/

namespace Arche.Lessons.First.G1Motions.Quadrilaterals

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point with the coordinates `x`, `y`. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

theorem dist_sq (x y x' y' : ℝ) : dist (pt x y) (pt x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [pt, Real.dist_eq, sq_abs]

/-- A distance is found from its square. -/
theorem dist_of_sq {P Q : Plane} {d : ℝ} (hd : 0 ≤ d) (h : dist P Q ^ 2 = d ^ 2) : dist P Q = d :=
  (pow_left_inj₀ dist_nonneg hd two_ne_zero).1 h

/-- The quadrilaterals `ABCD` and `A'B'C'D'` have equal corresponding sides. -/
def SameSides (A B C D A' B' C' D' : Plane) : Prop :=
  dist A B = dist A' B' ∧ dist B C = dist B' C' ∧ dist C D = dist C' D' ∧ dist D A = dist D' A'

/-- There is an isometry of the plane, a map that keeps all distances, that sends `A, B, C, D` to
`A', B', C', D'`. -/
def Congruent (A B C D A' B' C' D' : Plane) : Prop :=
  ∃ f : Plane → Plane, (∀ P Q, dist (f P) (f Q) = dist P Q) ∧
    f A = A' ∧ f B = B' ∧ f C = C' ∧ f D = D'

/-- An isometry keeps the distances of `A` and `C` and of `B` and `D`. -/
theorem Congruent.diagonals {A B C D A' B' C' D' : Plane} (h : Congruent A B C D A' B' C' D') :
    dist A' C' = dist A C ∧ dist B' D' = dist B D := by
  obtain ⟨f, hf, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨hf A C, hf B D⟩

/-- Certifies `geo.motions.false-sides.witness`. All sides of the square and of the rhombus have the
length 5, the squares of the diagonals `AC` and `A'C'` are 50 and 80, no isometry sends one figure
to the other, and so the claim is false. -/
theorem witness :
    (dist (pt 0 0) (pt 5 0) = 5 ∧ dist (pt 5 0) (pt 5 5) = 5 ∧ dist (pt 5 5) (pt 0 5) = 5 ∧
      dist (pt 0 5) (pt 0 0) = 5) ∧
    (dist (pt 0 0) (pt 5 0) = 5 ∧ dist (pt 5 0) (pt 8 4) = 5 ∧ dist (pt 8 4) (pt 3 4) = 5 ∧
      dist (pt 3 4) (pt 0 0) = 5) ∧
    dist (pt 0 0) (pt 5 5) ^ 2 = 50 ∧ dist (pt 0 0) (pt 8 4) ^ 2 = 80 ∧
    ¬ Congruent (pt 0 0) (pt 5 0) (pt 5 5) (pt 0 5) (pt 0 0) (pt 5 0) (pt 8 4) (pt 3 4) ∧
    ¬ ∀ A B C D A' B' C' D' : Plane, SameSides A B C D A' B' C' D' →
      Congruent A B C D A' B' C' D' := by
  have side : ∀ x y x' y' : ℝ, (x - x') ^ 2 + (y - y') ^ 2 = 5 ^ 2 →
      dist (pt x y) (pt x' y') = 5 := fun x y x' y' h =>
    dist_of_sq (by norm_num) (by rw [dist_sq, h])
  have s1 := side 0 0 5 0 (by norm_num)
  have s2 := side 5 0 5 5 (by norm_num)
  have s3 := side 5 5 0 5 (by norm_num)
  have s4 := side 0 5 0 0 (by norm_num)
  have r2 := side 5 0 8 4 (by norm_num)
  have r3 := side 8 4 3 4 (by norm_num)
  have r4 := side 3 4 0 0 (by norm_num)
  have d1 : dist (pt 0 0) (pt 5 5) ^ 2 = 50 := by rw [dist_sq]; norm_num
  have d2 : dist (pt 0 0) (pt 8 4) ^ 2 = 80 := by rw [dist_sq]; norm_num
  have hn : ¬ Congruent (pt 0 0) (pt 5 0) (pt 5 5) (pt 0 5) (pt 0 0) (pt 5 0) (pt 8 4) (pt 3 4) := by
    intro h
    rw [h.diagonals.1, d1] at d2
    norm_num at d2
  exact ⟨⟨s1, s2, s3, s4⟩, ⟨s1, r2, r3, r4⟩, d1, d2, hn, fun h => hn (h _ _ _ _ _ _ _ _
    ⟨rfl, by rw [s2, r2], by rw [s3, r3], by rw [s4, r4]⟩)⟩

/-- From the section "What is true": equal sides and one equal diagonal are not enough. Here
`A = A' = (0, 0)`, `B = B' = (1, 1)`, `C = C' = (2, 0)`, and `D = (1, -2)`, `D' = (1, 2)` lie on
different sides of the line `AC`. -/
theorem one_diagonal_not_enough :
    SameSides (pt 0 0) (pt 1 1) (pt 2 0) (pt 1 (-2)) (pt 0 0) (pt 1 1) (pt 2 0) (pt 1 2) ∧
    ¬ Congruent (pt 0 0) (pt 1 1) (pt 2 0) (pt 1 (-2)) (pt 0 0) (pt 1 1) (pt 2 0) (pt 1 2) := by
  refine ⟨⟨rfl, rfl, dist_of_sq dist_nonneg ?_, dist_of_sq dist_nonneg ?_⟩, fun h => ?_⟩
  · rw [dist_sq, dist_sq]; norm_num
  · rw [dist_sq, dist_sq]; norm_num
  · have h1 := congrArg (· ^ 2) h.diagonals.2
    simp only [dist_sq] at h1
    norm_num at h1

end Arche.Lessons.First.G1Motions.Quadrilaterals
