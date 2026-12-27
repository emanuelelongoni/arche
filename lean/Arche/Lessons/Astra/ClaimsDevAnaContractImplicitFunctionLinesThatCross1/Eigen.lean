import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Eigen
open Matrix Module
def M (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.1,z.2; z.2,-z.1]

lemma square {z : ℝ × ℝ} {r : ℝ} (h : End.HasEigenvalue (M z).mulVecLin r) :
    r^2 = z.1^2 + z.2^2 := by
  rw [End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_mulVecLin, spectrum.mem_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  simp [Matrix.det_fin_two, Matrix.algebraMap_eq_diagonal, M] at h
  nlinarith

lemma kernel (L : (ℝ × ℝ) →L[ℝ] ℝ) : ∃ v, v ≠ 0 ∧ L v = 0 := by
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  by_cases p : L a = 0
  · exact ⟨a,by simp [a],p⟩
  refine ⟨L a • b - L b • a,?_,by simp [mul_comm]⟩
  intro e
  exact p (by simpa [a,b] using congrArg Prod.snd e)

theorem certificate : ¬ ∃ l : ℝ × ℝ → ℝ, DifferentiableAt ℝ l 0 ∧
    ∀ᶠ z in 𝓝 0, End.HasEigenvalue (M z).mulVecLin (l z) := by
  rintro ⟨l,dl,ev⟩
  have z : l 0 = 0 := by
    have h := square ev.self_of_nhds
    simpa using h
  let L := fderiv ℝ l 0
  obtain ⟨v,hv,kv⟩ := kernel L
  have near : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0) |>.tendsto
  have bound := dl.hasFDerivAt.isLittleO.bound (show (0:ℝ) < 1/2 by norm_num)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,e,d⟩ := (pos.and (near.eventually (ev.and bound))).exists
  have nz := norm_pos_iff.mpr (smul_ne_zero (ne_of_gt (show 0 < t from ht)) hv)
  simp only [z,sub_zero,map_smul,show fderiv ℝ l 0 v = 0 from kv,smul_zero] at d
  have b : ‖t • v‖ ≤ ‖l (t • v)‖ := by
    rw [Prod.norm_def,max_le_iff]
    constructor <;> rw [Real.norm_eq_abs,Real.norm_eq_abs] <;>
      apply abs_le_of_sq_le_sq _ (abs_nonneg _) <;> rw [sq_abs,square e] <;> nlinarith [sq_nonneg (t • v).1,sq_nonneg (t • v).2]
  linarith
end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Eigen
