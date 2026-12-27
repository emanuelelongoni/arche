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

def forces (E : Set P) : Prop :=
  ∀ A : P ≃ₗ[ℝ] P, A '' E = E → keeps A

lemma sufficient (E : Set P) (b : Bornology.IsBounded E)
    (n : (interior E).Nonempty) : forces E := by
  intro A eq T _
  have h := addHaar_image_linearMap volume A.toLinearMap E
  rw [LinearEquiv.coe_toLinearMap,eq] at h
  have pos := (isOpen_interior.measure_pos volume n).trans_le (measure_mono interior_subset)
  have one : ENNReal.ofReal |LinearMap.det A.toLinearMap| = 1 := by
    apply (ENNReal.mul_left_inj pos.ne' b.measure_lt_top.ne).mp
    rw [one_mul,h.symm]
  change volume (A.toLinearMap '' T) = _
  rw [addHaar_image_linearMap,one,one_mul]

theorem disc :
    forces {x : P | x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∧
    (∀ r : ℝ, 0 < r → ∀ R : P ≃L[ℝ] P, forces (R '' Icc (fun _ => -r) (fun _ => r))) ∧
    ¬ forces univ ∧ ¬ forces {x : P | x 1 = 0} := by
  let A : P ≃ₗ[ℝ] P := LinearEquiv.smulOfUnit (M := P) (Units.mk0 (2:ℝ) (by norm_num))
  have act (x : P) : A x = 2 • x := by
    change (2 : ℝ) • x = (2:ℕ) • x
    simp [two_smul]
  have no : ¬ keeps A := by
    have e : (A : P → P) = fun x => ![2*x 0,2*x 1] := by
      funext x
      rw [act]
      ext i
      fin_cases i <;> simp [two_smul,two_mul]
    rw [e]
    simpa using mt (test 2 0 0 2).mp (by norm_num)
  refine ⟨?_,?_,fun h => no (h A (image_univ.trans A.surjective.range_eq)),fun h => no (h A ?_)⟩
  · apply sufficient
    · refine (isCompact_Icc (a := fun _ : Fin 2 => (-1:ℝ)) (b := fun _ => 1)).isBounded.subset ?_
      intro x hx
      change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx
      constructor <;> intro i <;> fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    · have o : IsOpen {x : P | x 0 ^ 2 + x 1 ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
      have sub : {x : P | x 0^2+x 1^2 < 1} ⊆ {x : P | x 0^2+x 1^2 ≤ 1} :=
        fun x hx => (show x 0^2+x 1^2 < 1 from hx).le
      exact ⟨0,interior_maximal sub o (by simp)⟩
  · intro r hr R
    apply sufficient _ (isCompact_Icc.image R.continuous).isBounded
    let W := Set.pi univ (fun _ : Fin 2 => Ioo (-r) r)
    have o : IsOpen W := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have h : (0 : P) ∈ W := fun _ _ => ⟨neg_lt_zero.mpr hr,hr⟩
    have sub : W ⊆ Icc (fun _ => -r) (fun _ => r) :=
      fun x hx => ⟨fun j => (hx j trivial).1.le, fun j => (hx j trivial).2.le⟩
    exact ⟨R 0,interior_maximal (image_mono sub) (R.isOpenMap _ o) (mem_image_of_mem _ h)⟩
  · ext y
    obtain ⟨x,rfl⟩ := A.surjective y
    rw [A.injective.mem_set_image]
    simp [act,two_smul,← two_mul]

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Area
