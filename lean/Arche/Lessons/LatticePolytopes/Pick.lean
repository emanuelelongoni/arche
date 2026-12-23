import Arche.Lessons.LatticePolytopes.Leading

open Set Polynomial MeasureTheory

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Pick
open Shared Volume Leading

/-- geo.lattice-polytopes.pick.proof. -/
theorem pick {P : Set (Fin 2 → ℝ)} (hP : IsLatticePolytope P) (hd : pdim P = 2) :
    volume.real P = pts (interior P) + (pts (frontier P) : ℝ) / 2 - 1 ∧
    ehr P = C ((pts (interior P) : ℚ) + (pts (frontier P) : ℚ) / 2 - 1) * X ^ 2 +
      C ((pts (frontier P) : ℚ) / 2) * X + 1 ∧
    ∀ t : ℕ, (L P t : ℚ) = ((pts (interior P) : ℚ) + (pts (frontier P) : ℚ) / 2 - 1) * t ^ 2 +
      (pts (frontier P) : ℚ) / 2 * t + 1 := by
  obtain ⟨-, -, -, -, hval, -, hdeg, h0⟩ := Ehrhart.ehrhart hP
  -- Step 1: `L_P(t) = α t² + β t + 1`, and the values at `1` and `-1`
  obtain ⟨α, hα⟩ : ∃ α, (ehr P).coeff 2 = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, (ehr P).coeff 1 = β := ⟨_, rfl⟩
  have form : ehr P = C α * X ^ 2 + C β * X + 1 := by
    have h := (ehr P).as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hα, hβ,
      coeff_zero_eq_eval_zero, h0] at h
    rw [h]
    simp only [map_one, pow_zero, pow_one, mul_one]; ring
  have e1 : α + β + 1 = pts (interior P) + pts (frontier P) := by
    have h := hval 1
    rw [L_one, pts_split hP, form] at h
    simpa using h.symm
  have e2 : α - β + 1 = pts (interior P) := by
    have h := Reciprocity.reciprocity hP 1 le_rfl
    rw [Linner_one hP hd, hd, form] at h
    simp at h
    linarith
  -- Step 2
  have a : α = (pts (interior P) : ℚ) + (pts (frontier P) : ℚ) / 2 - 1 := by linarith
  have b : β = (pts (frontier P) : ℚ) / 2 := by linarith
  refine ⟨?_, by rw [form, a, b], fun t => ?_⟩
  · rw [← coeff_full hP hd, hα, a]; push_cast; ring
  · rw [hval t, form, a, b]; simp

end Arche.Lessons.LatticePolytopes.Pick
