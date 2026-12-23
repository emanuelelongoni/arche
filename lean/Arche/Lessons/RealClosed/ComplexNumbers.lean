import Arche.Lessons.RealClosed.AdjoinI
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Complex.Module

/-! # The remark in logic.real.adjoin-i: `ℂ = ℝ(i)` is algebraically closed -/

open IntermediateField
namespace Arche.Lessons.RealClosed.ComplexNumbers

/-- For `R = ℝ` the theorem `logic.real.adjoin-i` is the fundamental theorem of algebra. -/
theorem isAlgClosed_complex : IsAlgClosed ℂ := by
  refine AdjoinI.isAlgClosed_adjoin_i (R := ℝ) (i := Complex.I)
    (fun a ha => ⟨√a, Real.sq_sqrt ha.le⟩)
    (fun f hf => IsRealClosed.exists_isRoot_of_odd_natDegree hf) Complex.I_sq ?_
  rw [eq_top_iff]
  intro z _
  rw [← Complex.re_add_im z]
  exact add_mem (_root_.algebraMap_mem _ z.re)
    (mul_mem (_root_.algebraMap_mem _ z.im) (mem_adjoin_simple_self ℝ Complex.I))

end Arche.Lessons.RealClosed.ComplexNumbers
