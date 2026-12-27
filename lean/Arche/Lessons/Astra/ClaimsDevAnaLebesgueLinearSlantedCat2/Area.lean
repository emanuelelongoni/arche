import Mathlib

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Area

abbrev P := Fin 2 → ℝ
def square : Set P := Icc 0 1
lemma unit : volume square = 1 := by simp [square,Real.volume_Icc_pi]

theorem fromOne (A : P ≃ₗ[ℝ] P) (E : Set P) (h : volume E = 3)
    (k : volume (A '' E) = 12) :
    (∀ D : Set P, volume D = 5 → volume (A '' D) = 20) ∧
    volume (A '' (A '' square)) = 16 ∧
    (∀ B : Set P, volume B = 4 → volume (A ⁻¹' B) = 1) := by
  have scale (T : Set P) := addHaar_image_linearMap volume A.toLinearMap T
  have e : ENNReal.ofReal |LinearMap.det A.toLinearMap| = 4 := by
    apply (ENNReal.mul_left_inj (show (3:ℝ≥0∞) ≠ 0 by norm_num) (by finiteness)).mp
    have eq := scale E
    rw [h] at eq
    rw [← eq]
    exact k.trans (by norm_num)
  have eq (T : Set P) : volume (A '' T) = 4 * volume T := by
    simpa only [e,LinearEquiv.coe_toLinearMap] using scale T
  refine ⟨fun D hd => by rw [eq,hd]; norm_num,by rw [eq,eq,unit]; norm_num,fun B hb => ?_⟩
  apply (ENNReal.mul_right_inj (show (4:ℝ≥0∞) ≠ 0 by norm_num) (by finiteness)).mp
  rw [← eq,image_preimage_eq _ A.surjective,hb,mul_one]

def keeps (f : P → P) : Prop := ∀ E : Set P, MeasurableSet E → volume (f '' E) = volume E

lemma test (a b c d : ℝ) :
    keeps (fun x => ![a*x 0 + b*x 1, c*x 0 + d*x 1]) ↔ |a*d-b*c| = 1 := by
  let A := Matrix.toLin' !![a,b;c,d]
  have e (x : P) : A x = ![a*x 0 + b*x 1,c*x 0 + d*x 1] := by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  have s (T : Set P) : volume (A '' T) = ENNReal.ofReal |a*d-b*c| * volume T := by
    rw [addHaar_image_linearMap]
    simp [A, Matrix.det_fin_two]
  rw [← funext e]
  constructor
  · intro h
    have u := h square measurableSet_Icc
    rw [s,unit,mul_one] at u
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using congrArg ENNReal.toReal u
  · intro h T _
    rw [s,h,ENNReal.ofReal_one,one_mul]

theorem which :
    keeps (fun x => ![x 0 + 100*x 1, x 1]) ∧
    keeps (fun x => ![2*x 0, x 1/2]) ∧
    keeps (fun x => ![x 1, x 0]) ∧
    ¬ keeps (fun x => ![x 0+x 1,x 0-x 1]) ∧
    ¬ keeps (fun x => ![x 0+x 1,x 0+x 1]) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using (test 1 100 0 1).mpr (by norm_num)
  · simpa [div_eq_mul_inv,mul_comm] using (test 2 0 0 (1/2)).mpr (by norm_num)
  · simpa using (test 0 1 1 0).mpr (by norm_num)
  · simpa [sub_eq_add_neg] using mt (test 1 1 1 (-1)).mp (by norm_num)
  · simpa using mt (test 1 1 1 1).mp (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Area
