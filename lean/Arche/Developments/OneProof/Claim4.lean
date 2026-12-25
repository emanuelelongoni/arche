import Arche.Developments.OneProof.Pictures

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in
the section "A picture is a point": how one finds the numbers of the fern.
-/

open Set Metric Pictures

/-- The linear parts of the four maps of the fern. -/
noncomputable def fern : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0.85, 0.04; -0.04, 0.85], !![0.2, -0.26; 0.23, 0.22], !![-0.15, 0.28; 0.26, 0.24],
    !![0, 0; 0, 0.16]]

/-- The claim `m4`. For the fern one factor, `0.86`, serves all four parts. -/
theorem certificate :
    (∀ (m : ℕ) [NeZero m] (S : Fin m → Plane → Plane) (q : ℝ), 0 ≤ q → q < 1 →
      ∀ h : Shorten q S, ∀ K : Picture, (K : Set Plane) = ⋃ i, S i '' K → ∀ Y : Picture,
        dist Y K ≤ dist Y (round S h Y) / (1 - q)) ∧
    (0.86 : ℝ) < 1 ∧ ∀ i (p : Plane), ‖(fern i).toEuclideanLin p‖ ≤ 0.86 * ‖p‖ := by
  refine ⟨fun m _ S q hq hq1 h K hK Y =>
    dist_fixed_le hq hq1 h (TopologicalSpace.NonemptyCompacts.ext hK.symm) Y, by norm_num,
    fun i p => ?_⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp [fern, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;>
    nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 0 + p 1), sq_nonneg (p 0), sq_nonneg (p 1)]

end Arche.Developments.OneProof.Claim4
