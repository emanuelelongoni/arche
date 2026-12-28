import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Lift
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem regular (f d : ℝ → ℝ) (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x)
    (hd : ContinuousOn d (Icc 0 1)) :
    let K := f '' (Icc 0 1 ∩ d ⁻¹' {0})
    IsCompact K ∧ volume K = 0 ∧ ∀ c ∉ K, (Icc (0:ℝ) 1 ∩ f ⁻¹' {c}).Finite := by
  have cont : ContinuousOn f (Icc 0 1) := fun x hx => (hf x hx).continuousWithinAt
  refine ⟨(isCompact_Icc.of_isClosed_subset (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left).image_of_continuousOn
    (cont.mono inter_subset_left), ?_, ?_⟩
  · apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro x hx
      have h := (hf x hx.1).mono (inter_subset_left (t := d ⁻¹' {0}))
      rw [show d x = 0 from hx.2] at h
      simpa using h.hasFDerivWithinAt
    · simp
  · intro c hc
    by_contra hi
    have hK := isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := c))) inter_subset_left
    obtain ⟨x,hx,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hK Subset.rfl
    have h := (hf x hx.1).mono (inter_subset_left (t := f ⁻¹' {c}))
    have z : HasDerivWithinAt f 0 (Icc 0 1 ∩ f ⁻¹' {c}) x :=
      (hasDerivWithinAt_const _ _ c).congr (fun y hy => hy.2) hx.2
    exact hc ⟨x,⟨hx.1,(h.derivWithin ha.uniqueDiffWithinAt).symm.trans (z.derivWithin ha.uniqueDiffWithinAt)⟩,hx.2⟩

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Lift
