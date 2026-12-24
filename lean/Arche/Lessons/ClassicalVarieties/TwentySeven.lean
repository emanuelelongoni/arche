import Arche.Lessons.ClassicalVarieties.TenLines
import Arche.Lessons.ClassicalVarieties.CubicLine

/-!
# Twenty-seven lines on every smooth cubic surface

geo.classical-varieties.twenty-seven.proof. Steps 1 and 2 are in `ResidualConic`, Step 3 in
`FivePlanes` and `TenLines`, Step 4 in `TenLines`. This file states the result for a form `F`.
-/

namespace Arche.Lessons.ClassicalVarieties.TwentySeven

open Module Shared CubicForms

variable {K : Type*} [Field K] [CharZero K]

/-- The planes through `L` that contain a further line of the surface. -/
def planesThrough (F : MvPolynomial (Fin 4) K) (L : Submodule K (Fin 4 → K)) :
    Set (Submodule K (Fin 4 → K)) :=
  {E | IsPlane E ∧ L ≤ E ∧ ∃ M ∈ linesOn F, M ≤ E ∧ M ≠ L}

theorem linesOn_eq {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous 3) :
    linesOn F = FivePlanes.lines (polar F) := by
  ext L
  exact and_congr Iff.rfl (zeroOn_iff hF L)

theorem planes_eq {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous 3)
    (L : Submodule K (Fin 4 → K)) :
    planesThrough F L = FivePlanes.planes (polar F) L := by
  unfold planesThrough FivePlanes.planes
  rw [linesOn_eq hF]
  rfl

variable [IsAlgClosed K]

/-- geo.classical-varieties.twenty-seven.proof. For every smooth form `F` of degree 3 in four
variables: (a) there are exactly 27 lines on the surface; (b) for every line `L` on it exactly
five planes through `L` contain further lines, each of them contains exactly two, and these ten
lines are exactly the lines other than `L` that have a common point with `L`. -/
theorem twenty_seven (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous 3) (sm : Smooth F) :
    ((linesOn F).Finite ∧ (linesOn F).ncard = 27) ∧
    ∀ L ∈ linesOn F,
      ((planesThrough F L).Finite ∧ (planesThrough F L).ncard = 5) ∧
      (∀ E ∈ planesThrough F L, {M ∈ linesOn F | M ≤ E ∧ M ≠ L}.Finite ∧
        {M ∈ linesOn F | M ≤ E ∧ M ≠ L}.ncard = 2) ∧
      {M ∈ linesOn F | M ≠ L ∧ Meets M L} =
        ⋃ E ∈ planesThrough F L, {M ∈ linesOn F | M ≤ E ∧ M ≠ L} ∧
      {M ∈ linesOn F | M ≠ L ∧ Meets M L}.ncard = 10 := by
  have hV : finrank K (Fin 4 → K) = 4 := by simp
  have H := polar_sym F
  have sm' := (smooth_iff hF).mp sm
  constructor
  · obtain ⟨L, hL⟩ := CubicLine.cubic_line F hF sm
    have hL' : L ∈ FivePlanes.lines (polar F) := linesOn_eq hF ▸ hL
    have := TenLines.count hV H sm' hL'
    rw [linesOn_eq hF]
    exact ⟨Set.finite_of_ncard_ne_zero (by omega), this⟩
  · intro L hL
    rw [linesOn_eq hF] at hL
    simp only [planes_eq hF, linesOn_eq hF]
    obtain ⟨h5, h2⟩ := FivePlanes.five hV H sm' hL
    refine ⟨⟨Set.finite_of_ncard_ne_zero (by omega), h5⟩, fun E hE => ?_,
      TenLines.meeting hL, TenLines.ten hV H sm' hL⟩
    have := h2 E hE
    exact ⟨Set.finite_of_ncard_ne_zero (by rw [FivePlanes.further] at this; omega), this⟩

end Arche.Lessons.ClassicalVarieties.TwentySeven
