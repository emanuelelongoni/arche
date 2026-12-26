import Arche.Lessons.Positive.Powers

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Powers
open Filter Topology Matrix
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def vanish (A : M) := ∀ i j, Tendsto (fun k : ℕ => (A^k) i j) atTop (𝓝 0)
def A : M := !![1/2,100;0,1/3]
def B : M := !![0,2;1/4,0]
def C : M := !![1/2,1/2;1/2,1/2]
def D : M := !![9/10,9/10;0,-9/10]
def E : M := !![0,1;-1,0]

lemma criterion (F : M) :
    vanish F ↔ ∀ z ∈ spectrum ℂ F, ‖z‖ < 1 := by
  rw [← Arche.Lessons.Positive.Powers.nilpotentParts]
  exact ⟨fun h => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i),
    fun h i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j⟩

lemma roots (F : M) (z : ℂ) : z ∈ spectrum ℂ F ↔
    (z-F 0 0)*(z-F 1 1)-F 0 1*F 1 0 = 0 := by
  rw [spectrum.mem_iff,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not]
  change (scalar (Fin 2) z - F).det = 0 ↔ _
  simp [det_fin_two,scalar_apply]

lemma first (z : ℂ) : z ∈ spectrum ℂ A ↔ z = 1/2 ∨ z = 1/3 := by
  simp [roots,A,sub_eq_zero]
lemma second (z : ℂ) : z ∈ spectrum ℂ B ↔
    z = ↑(Real.sqrt (1/2)) ∨ z = -↑(Real.sqrt (1/2)) := by
  rw [roots,← sq_eq_sq_iff_eq_or_eq_neg, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  simp [B,sub_eq_zero,pow_two]
  ring_nf
lemma fourth (z : ℂ) : z ∈ spectrum ℂ D ↔ z = 9/10 ∨ z = -9/10 := by
  simp [roots,D,sub_eq_add_neg,add_eq_zero_iff_eq_neg]
lemma rotation (k : ℕ) : (E^k)ᵀ * E^k = 1 ∧ (E^k).det = 1 := by
  constructor
  · have e : Eᵀ * E = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [E,Matrix.mul_apply,Fin.sum_univ_two,one_apply,Function.swap]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',transpose_mul,mul_assoc,← mul_assoc Eᵀ,e,one_mul,ih]
  · rw [det_pow, show E.det = 1 by norm_num [E,det_fin_two],one_pow]

theorem which_vanish :
    vanish A ∧ vanish B ∧ ¬ vanish C ∧ vanish D ∧ ¬ vanish E ∧
    (∀ z, z ∈ spectrum ℂ A ↔ z = 1/2 ∨ z = 1/3) ∧
    (∀ z, z ∈ spectrum ℂ B ↔ z = ↑(Real.sqrt (1/2)) ∨ z = -↑(Real.sqrt (1/2))) ∧
    B^2 = (1/2 : ℂ) • (1 : M) ∧
    C *ᵥ ![1,1] = ![1,1] ∧
    (∀ z, z ∈ spectrum ℂ D ↔ z = 9/10 ∨ z = -9/10) ∧
    (∀ k : ℕ, (E^k)ᵀ * E^k = 1 ∧ (E^k).det = 1) := by
  refine ⟨(criterion _).mpr ?_, (criterion _).mpr ?_, ?_, (criterion _).mpr ?_, ?_,
    first, second, ?_, ?_, fourth, rotation⟩
  · intro z hz
    rcases (first z).mp hz with rfl|rfl <;> norm_num
  · intro z hz
    have h : Real.sqrt (1/2) < 1 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    rcases (second z).mp hz with rfl|rfl <;>
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using h
  · intro h
    have e := (criterion C).mp h 1 (by rw [roots]; norm_num [C])
    simp at e
  · intro z hz
    rcases (fourth z).mp hz with rfl|rfl <;> norm_num
  · intro h
    have e := (criterion E).mp h Complex.I (by rw [roots]; norm_num [E,Complex.I_mul_I])
    simp at e
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [pow_two,B,mul_fin_two,one_apply]
  · ext i; fin_cases i <;> norm_num [C,mulVec,dotProduct,Fin.sum_univ_two]

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Powers
