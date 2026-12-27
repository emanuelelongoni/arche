import Mathlib
open MeasureTheory Metric Real Set
open scoped Matrix ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Ellipse
noncomputable section
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev Q := EuclideanSpace ℝ (Fin 3)
abbrev disc := closedBall (0 : P) 1

private lemma area (M : Matrix (Fin 2) (Fin 2) ℝ) :
    volume.real (M.toLpLin 2 2 '' disc) = π * |M.det| := by
  rw [measureReal_def, Measure.addHaar_image_linearMap, LinearMap.det_toLpLin,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  simp [pi_pos.le, mul_comm]

def stretch (a b t : ℝ) : Set P :=
  (fun x : P => !₂[a * x 0 * cos t - b * x 1 * sin t, a * x 0 * sin t + b * x 1 * cos t]) '' disc

private lemma scaled (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    volume.real (stretch a b t) / π = a*b := by
  let M := !![a*cos t, -b*sin t; a*sin t, b*cos t]
  have h : stretch a b t = M.toLpLin 2 2 '' disc := by
    unfold stretch
    congr 1
    funext x
    ext i
    fin_cases i <;> simp [M, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring
  have hm : M.det = a*b := by
    simp [M, Matrix.det_fin_two]
    linear_combination a*b * sin_sq_add_cos_sq t
  rw [h, area, hm, abs_of_pos (mul_pos ha hb)]
  field_simp

theorem stretchedDisc :
    volume.real (stretch 2 5 0) / π = 10 ∧
    volume.real (stretch 4 (1/4) 0) / π = 1 ∧
    volume.real (stretch 8 (1/2) (π/6)) / π = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [scaled _ _ _ (by norm_num) (by norm_num)] <;> norm_num

private lemma mem (x : P) : x ∈ disc ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall, dist_zero_right]
  have h : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
  constructor <;> intro ht <;> nlinarith [norm_nonneg x]

theorem ellipses :
    volume.real {x : P | x 0 ^ 2 / 4 + x 1 ^ 2 / 9 ≤ 1} = π * 6 ∧
    volume.real ((fun x : Q => !₂[2*x 0 + x 1 + x 2, 2*x 1 + x 2, 2*x 2]) ''
      closedBall 0 1) = (4/3)*π * 8 ∧
    volume.real {x : P | (x 0 / 3)^2 + (x 0 + x 1)^2 ≤ 1} = π * 3 := by
  refine ⟨?_, ?_, ?_⟩
  · let M := !![(2:ℝ),0;0,3]
    have h : {x : P | x 0 ^ 2 / 4 + x 1 ^ 2 / 9 ≤ 1} = M.toLpLin 2 2 '' disc := by
      ext x
      constructor
      · intro hx
        refine ⟨!₂[x 0/2, x 1/3], (mem _).mpr ?_, ?_⟩
        · change x 0 ^ 2 / 4 + x 1 ^ 2 / 9 ≤ 1 at hx
          change (x 0/2)^2 + (x 1/3)^2 ≤ 1
          linarith
        · ext i
          fin_cases i <;> simp [M, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring
      · rintro ⟨y,hy,rfl⟩
        simp [M, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
        linarith [ (mem _).mp hy ]
    rw [h, area]
    norm_num [M, Matrix.det_fin_two]
  · let M := !![(2:ℝ),1,1;0,2,1;0,0,2]
    have h : (fun x : Q => !₂[2*x 0 + x 1 + x 2, 2*x 1 + x 2, 2*x 2]) = M.toLpLin 2 2 := by
      funext x
      ext i
      fin_cases i <;> simp [M, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, measureReal_def, Measure.addHaar_image_linearMap, LinearMap.det_toLpLin,
      EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num [M, Matrix.det_fin_three, ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  · let M := !![(3:ℝ),0;-3,1]
    have h : {x : P | (x 0 / 3)^2 + (x 0 + x 1)^2 ≤ 1} = M.toLpLin 2 2 '' disc := by
      ext x
      constructor
      · intro hx
        refine ⟨!₂[x 0/3, x 0+x 1], (mem _).mpr hx, ?_⟩
        ext i
        fin_cases i <;> simp [M, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring
      · rintro ⟨y,hy,rfl⟩
        simp [M, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
        linarith [(mem _).mp hy]
    rw [h, area]
    norm_num [M, Matrix.det_fin_two]

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Ellipse
