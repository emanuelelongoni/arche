import Arche.Developments.BoatInThePainting.Claim4
import Arche.Lessons.First.G1Infinity.FalseFourPoints

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.geo.infinity.frames.boat-in-the-painting`.

The completed real plane is `ℙ(ℝ × ℝ²)`, with the height first, and `pl x y` is the point `(x, y)` of
the plane in it, that is, the point of the vector `(1, x, y)`.
-/

namespace Arche.Developments.BoatInThePainting.Claim2

open Module
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.AffineMaps (IsProjective height_one_ne_zero)
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt)
open Arche.Lessons.First.G1Infinity.FalseFourPoints (pl pl_eq)
open Claim4 (IsFrame isFrame_iff frames)

/-- The determinant of the vectors `B - A` and `C - A`. It is `0` if and only if the three points are on
one line. -/
def det (A B C : ℝ × ℝ) : ℝ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

theorem isPt_pl (x y : ℝ) : IsPt (pl x y) ((1, (x, y)) : ℝ × (ℝ × ℝ)) :=
  ⟨height_one_ne_zero ℝ _, pl_eq x y⟩

/-- Three points that are not on one line have linearly independent vectors. -/
theorem independent {A B C : ℝ × ℝ} (h : det A B C ≠ 0) :
    LinearIndependent ℝ ![((1, A) : ℝ × (ℝ × ℝ)), (1, B), (1, C)] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp [Fin.sum_univ_three, Prod.ext_iff] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  have e1 : g 1 * det A B C = 0 := by
    unfold det
    linear_combination (C.2 - A.2) * (h2 - A.1 * h1) - (C.1 - A.1) * (h3 - A.2 * h1)
  have e2 : g 2 * det A B C = 0 := by
    unfold det
    linear_combination (B.1 - A.1) * (h3 - A.2 * h1) - (B.2 - A.2) * (h2 - A.1 * h1)
  have k1 := (mul_eq_zero.1 e1).resolve_right h
  have k2 := (mul_eq_zero.1 e2).resolve_right h
  intro i
  fin_cases i
  · simpa [k1, k2] using h1
  · exact k1
  · exact k2

/-- Four points of the plane of which no three are on one line are a frame. -/
theorem frame_four {A B C D : ℝ × ℝ} (h1 : det B C D ≠ 0) (h2 : det A C D ≠ 0)
    (h3 : det A B D ≠ 0) (h4 : det A B C ≠ 0) :
    IsFrame (n := 2) ![pl A.1 A.2, pl B.1 B.2, pl C.1 C.2, pl D.1 D.2] := by
  have hv : ∀ i : Fin 4, IsPt (![pl A.1 A.2, pl B.1 B.2, pl C.1 C.2, pl D.1 D.2] i)
      (![((1, A) : ℝ × (ℝ × ℝ)), (1, B), (1, C), (1, D)] i) := by
    intro i
    fin_cases i <;> exact isPt_pl _ _
  refine (isFrame_iff (n := 2) hv).2 fun j => ?_
  fin_cases j
  · convert independent h1 using 1; ext i : 1; fin_cases i <;> rfl
  · convert independent h2 using 1; ext i : 1; fin_cases i <;> rfl
  · convert independent h3 using 1; ext i : 1; fin_cases i <;> rfl
  · convert independent h4 using 1; ext i : 1; fin_cases i <;> rfl

theorem dim_three : finrank ℝ (ℝ × (ℝ × ℝ)) = 2 + 1 := by simp

/-- The theorem on frames for four points of the plane. -/
theorem four_points {A B C D A' B' C' D' : ℝ × ℝ} (h1 : det B C D ≠ 0) (h2 : det A C D ≠ 0)
    (h3 : det A B D ≠ 0) (h4 : det A B C ≠ 0) (h1' : det B' C' D' ≠ 0) (h2' : det A' C' D' ≠ 0)
    (h3' : det A' B' D' ≠ 0) (h4' : det A' B' C' ≠ 0) :
    ∃! g : ℙ ℝ (ℝ × (ℝ × ℝ)) → ℙ ℝ (ℝ × (ℝ × ℝ)), IsProjective g ∧
      g (pl A.1 A.2) = pl A'.1 A'.2 ∧ g (pl B.1 B.2) = pl B'.1 B'.2 ∧
      g (pl C.1 C.2) = pl C'.1 C'.2 ∧ g (pl D.1 D.2) = pl D'.1 D'.2 := by
  have h := frames dim_three dim_three (frame_four h1 h2 h3 h4) (frame_four h1' h2' h3' h4')
  simpa [Fin.forall_fin_succ] using h

/-- The claim `m2`: the corners `(0,0), (r,0), (r,h), (0,h)` go to `A' = (0,0)`, `B' = (40,10)`,
`C' = (40,40)`, `D' = (0,60)`. -/
theorem certificate (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    ∃! g : ℙ ℝ (ℝ × (ℝ × ℝ)) → ℙ ℝ (ℝ × (ℝ × ℝ)), IsProjective g ∧
      g (pl 0 0) = pl 0 0 ∧ g (pl r 0) = pl 40 10 ∧ g (pl r h) = pl 40 40 ∧
      g (pl 0 h) = pl 0 60 := by
  have h0 : r * h ≠ 0 := (mul_pos hr hh).ne'
  refine four_points (A := (0, 0)) (B := (r, 0)) (C := (r, h)) (D := (0, h)) (A' := (0, 0))
    (B' := (40, 10)) (C' := (40, 40)) (D' := (0, 60)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [det, hr.ne', hh.ne']

end Arche.Developments.BoatInThePainting.Claim2
