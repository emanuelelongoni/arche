import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Powers

open Matrix

def A : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
def x : Fin 2 → ℝ := ![1,0]

theorem three_steps :
    A *ᵥ x = ![2,1] ∧ (A^2) *ᵥ x = ![5,4] ∧ (A^3) *ᵥ x = ![14,13] ∧
    A *ᵥ ![1,1] = (3:ℝ) • ![1,1] ∧ A *ᵥ ![1,-1] = ![1,-1] ∧
    x = (1/2:ℝ) • ![1,1] + (1/2:ℝ) • ![1,-1] ∧
    (∀ k : ℕ, (A^k) *ᵥ x = ![(3^k+1)/2,(3^k-1)/2]) ∧
    Tendsto (fun k : ℕ => ((A^k) *ᵥ x) 1 / ((A^k) *ᵥ x) 0) atTop (𝓝 1) := by
  have formula (k : ℕ) : (A^k) *ᵥ x = ![(3^k+1)/2,(3^k-1)/2] := by
    induction k with
    | zero => ext i; fin_cases i <;> norm_num [x]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih]
      ext i
      fin_cases i <;> simp [A,mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  refine ⟨?_,?_,?_,?_,?_,?_,formula,?_⟩
  · ext i; fin_cases i <;> norm_num [A,x,mulVec,dotProduct,Fin.sum_univ_two]
  · rw [formula]; norm_num
  · rw [formula]; norm_num
  · ext i; fin_cases i <;> norm_num [A,mulVec,dotProduct,Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A,mulVec,dotProduct,Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [x]
  have lim : Tendsto (fun n : ℕ => (2:ℝ)/(3^n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun n : ℕ => (3:ℝ)^n)
      (fun n => le_add_of_nonneg_right zero_le_one) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub lim
  rw [sub_zero] at h
  refine h.congr fun k => ?_
  simp [formula]
  field_simp
  ring

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Powers
