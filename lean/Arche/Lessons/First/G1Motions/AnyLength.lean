import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic
import Arche.Lessons.First.G1Affine.Averages

set_option autoImplicit false

/-!
# A map that keeps distances and is not affine

The length on the plane is the larger of the two coordinates, taken without sign.
-/

namespace Arche.Lessons.First.G1Motions.AnyLength

open Finset
open Arche.Lessons.First.G1Affine.Averages

/-- The length `‖(x, y)‖ = max(|x|, |y|)`. -/
def len (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

/-- The road with a corner, `f(t) = (t, |t|)`. -/
def road (t : ℝ) : ℝ × ℝ := (t, |t|)

/-- `‖f(s) - f(t)‖ = |s - t|`, because `||s| - |t|| ≤ |s - t|`. -/
theorem len_road (s t : ℝ) : len (road s - road t) = |s - t| :=
  max_eq_left (abs_abs_sub_abs_le s t)

/-- The midpoint of two points, the average with the weights 1/2 and 1/2. -/
noncomputable def mid {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (P Q : X) : X :=
  average (K := ℝ) (V := V) univ ![1 / 2, 1 / 2] ![P, Q]

theorem mid_line : mid (V := ℝ) (-1 : ℝ) 1 = 0 := by
  rw [mid, average_two (by norm_num) _ _ (0 : ℝ)]; simp

theorem mid_plane : mid (V := ℝ × ℝ) ((-1, 1) : ℝ × ℝ) (1, 1) = (0, 1) := by
  rw [mid, average_two (by norm_num) _ _ (0 : ℝ × ℝ)]
  ext <;> simp; norm_num

/-- An affine map sends midpoints to midpoints, so `f` is not affine: it sends 0 to `(0, 0)`, and
the midpoint of `f(-1)` and `f(1)` is `(0, 1)`. -/
theorem road_not_affine : ¬ IsAffine (V := ℝ) (W := ℝ × ℝ) ℝ road := by
  intro h
  have h1 := h.respects 2 ![1 / 2, 1 / 2] ![(-1 : ℝ), 1] (by rw [Fin.sum_univ_two]; norm_num)
  have h2 : (fun i => road ((![(-1 : ℝ), 1] : Fin 2 → ℝ) i)) = ![(-1, 1), (1, 1)] := by
    ext i <;> fin_cases i <;> simp [road]
  rw [h2] at h1
  change road (mid (V := ℝ) (-1 : ℝ) 1) = mid (V := ℝ × ℝ) ((-1, 1) : ℝ × ℝ) (1, 1) at h1
  rw [mid_line, mid_plane] at h1
  simp [road] at h1

/-- Certifies `geo.motions.false-any-length.witness`. The map `f(t) = (t, |t|)` keeps distances and
has the three values of the prose, the midpoint of the outer two is not the middle one, `f` is not
affine, and so the claim is false. The last part says where the argument breaks: `(0, 0)` and
`(0, 1)` are different points that both have the distance 1 from `(-1, 1)` and from `(1, 1)`, and
these two points have the distance 2. -/
theorem witness :
    (∀ s t : ℝ, len (road s - road t) = |s - t|) ∧
    (road (-1) = (-1, 1) ∧ road 0 = (0, 0) ∧ road 1 = (1, 1) ∧
      mid (V := ℝ × ℝ) (road (-1)) (road 1) = (0, 1)) ∧
    ¬ IsAffine (V := ℝ) (W := ℝ × ℝ) ℝ road ∧
    (¬ ∀ f : ℝ → ℝ × ℝ, (∀ s t : ℝ, len (f s - f t) = |s - t|) →
      IsAffine (V := ℝ) (W := ℝ × ℝ) ℝ f) ∧
    (len ((0, 0) - (-1, 1)) = 1 ∧ len ((0, 0) - (1, 1)) = 1 ∧
      len ((0, 1) - (-1, 1)) = 1 ∧ len ((0, 1) - (1, 1)) = 1 ∧ len ((1, 1) - (-1, 1)) = 2) := by
  have ha : road (-1) = (-1, 1) := by simp [road]
  have hc : road 1 = (1, 1) := by simp [road]
  refine ⟨len_road, ⟨ha, by simp [road], hc, by rw [ha, hc, mid_plane]⟩, road_not_affine,
    fun h => road_not_affine (h road len_road), ?_⟩
  norm_num [len]

end Arche.Lessons.First.G1Motions.AnyLength
