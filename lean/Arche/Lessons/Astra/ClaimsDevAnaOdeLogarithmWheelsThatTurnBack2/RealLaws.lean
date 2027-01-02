import Mathlib

open Matrix NormedSpace
open scoped Matrix.Norms.Operator Real
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.RealLaws

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def row : Fin 6 → Mat :=
  ![!![0,-1;1,0], !![-1,0;0,-1], !![-1,1;0,-1],
    !![1,0;0,-1], !![-1,0;0,-2], !![2,1;1,1]]

def embed : ℂ →ₐ[ℝ] Mat where
  toFun z := !![z.re,-z.im;z.im,z.re]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' := by
    intro z w
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring
  map_mul' := by
    intro z w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  commutes' := by
    intro r
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma rotations :
    exp (embed (π / 2 * Complex.I)) = row 0 ∧ exp (embed (π * Complex.I)) = row 1 := by
  have cont : Continuous embed := embed.toLinearMap.continuous_of_finiteDimensional
  rw [← map_exp embed cont, ← map_exp embed cont, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [row, embed]

private lemma excluded (i : Fin 6) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
    ¬ ∃ B : Mat, exp B = row i := by
  rintro ⟨B, hB⟩
  let C := exp ((1/2:ℝ) • B)
  have h : C^2 = row i := by
    unfold C
    rw [sq, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    norm_num [hB]
  have hc : C * row i = row i * C := by rw [← h, sq, mul_assoc]
  have ha := congrArg (fun D : Mat => D 0 0) h
  rcases hi with rfl | rfl | rfl
  · have hb := congrArg (fun D : Mat => D 1 1) hc
    norm_num [row, sq, Matrix.mul_apply, Fin.sum_univ_two] at ha hb
    rw [show C 1 0 = 0 by linarith] at ha
    nlinarith [sq_nonneg (C 0 0)]
  · have hd := congrArg Matrix.det h
    rw [Matrix.det_pow] at hd
    norm_num [row, det_fin_two] at hd
    nlinarith [sq_nonneg C.det]
  · have hb := congrArg (fun D : Mat => D 1 0) hc
    norm_num [row, sq, Matrix.mul_apply, Fin.sum_univ_two] at ha hb
    rw [show C 1 0 = 0 by linarith] at ha
    nlinarith [sq_nonneg (C 0 0)]

private lemma last :
    ∃ a b : ℝ, 0 < b ∧ b < a ∧ ∃ P : Mat, IsUnit P ∧ row 5 * P = P * diagonal ![a,b] := by
  let a := (3 + Real.sqrt 5) / 2
  let b := (3 - Real.sqrt 5) / 2
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)
  have hba : b < a := by unfold a b; linarith
  refine ⟨a, b, by unfold b; nlinarith, hba, !![a-1,b-1;1,1], ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [det_fin_two]
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [row, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, a, b] <;> nlinarith

private lemma logLast : ∃ B : Mat, exp B = row 5 := by
  obtain ⟨a,b,hb,hba,P,hu,he⟩ := last
  let v : Fin 2 → ℝ := ![Real.log a, Real.log b]
  have ev : exp v = ![a,b] := by
    ext i
    have hx : exp v i = exp (v i) :=
      map_exp (Pi.evalRingHom (fun _ : Fin 2 => ℝ) i) (continuous_apply i) v
    rw [hx, ← Real.exp_eq_exp_ℝ]
    fin_cases i <;> simp [v, Real.exp_log hb, Real.exp_log (hb.trans hba)]
  refine ⟨P * diagonal v * P⁻¹, ?_⟩
  erw [Matrix.exp_conj P (diagonal v) hu, Matrix.exp_diagonal, ev, ← he, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]

theorem certificate :
    (∀ i : Fin 6, (∃ B : Mat, exp B = row i) ↔ i = 0 ∨ i = 1 ∨ i = 5) ∧
    exp (embed (π / 2 * Complex.I)) = row 0 ∧ exp (embed (π * Complex.I)) = row 1 ∧
    (∀ i : Fin 6, i = 2 ∨ i = 4 →
      (row i *ᵥ ![1,0] = (-1:ℝ) • ![1,0]) ∧ ∀ c : ℝ, row i ≠ c • (1 : Mat)) ∧
    (row 3).det < 0 ∧ (row 5).trace = 3 ∧ (row 5).det = 1 ∧
    ∃ a b : ℝ, 0 < b ∧ b < a ∧ ∃ P : Mat, IsUnit P ∧ row 5 * P = P * diagonal ![a,b] := by
  refine ⟨?_, rotations.1, rotations.2, ?_, ?_, ?_, ?_, last⟩
  · intro i
    constructor
    · intro he
      by_contra h
      exact excluded i (by revert h; fin_cases i <;> decide) he
    · rintro (rfl | rfl | rfl)
      · exact ⟨_, rotations.1⟩
      · exact ⟨_, rotations.2⟩
      · exact logLast
  · intro i hi
    constructor
    · rcases hi with rfl | rfl <;> ext j <;> fin_cases j <;>
        norm_num [row, mulVec, dotProduct, Fin.sum_univ_two]
    · intro c hc
      rcases hi with rfl | rfl
      · have h := congrArg (fun D : Mat => D 0 1) hc
        norm_num [row] at h
      · have h := congrArg (fun D : Mat => D 0 0) hc
        have k := congrArg (fun D : Mat => D 1 1) hc
        norm_num [row] at h k
        linarith
  · norm_num [row, det_fin_two]
  · norm_num [row, Matrix.trace, Fin.sum_univ_two]
  · norm_num [row, det_fin_two]

end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.RealLaws
