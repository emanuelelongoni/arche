import Mathlib

namespace Arche.Lessons.Astra.AnaRates1.Well

open Set Filter Topology
noncomputable section

/-- Fill the removable singularity of F(y)/y by the derivative at zero.
The resulting comparison interval gives an energy barrier on either side. -/
lemma well {V F : ℝ → ℝ} {a b w R : ℝ} (hR : 0 < R) (ha : 0 < a) (haw : a < w)
    (hwb : w < b) (d : ∀ y, |y| < R → HasDerivAt V (F y) y)
    (c : ContinuousOn F (Ioo (-R) R)) (z : F 0 = 0) (dz : HasDerivAt F (w^2) 0) :
    ∃ r δ : ℝ, 0 < r ∧ r < R ∧ 0 < δ ∧ δ ≤ r ∧ ∃ q : ℝ → ℝ,
      ContinuousOn q (Icc (-r) r) ∧
      (∀ y, |y| ≤ r → q y * y = F y ∧ a^2 < q y ∧ q y < b^2) ∧
      ∀ h, 0 < |h| → |h| < δ → V 0 < V h ∧ V h < V (-r) ∧ V h < V r := by
  let q := dslope F 0
  have cq : ContinuousOn q (Ioo (-R) R) :=
    (continuousOn_dslope (Ioo_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨c,dz.differentiableAt⟩
  have cq0 : ContinuousAt q 0 := continuousAt_dslope_same.mpr dz.differentiableAt
  have q0 : q 0 = w^2 := (dslope_same F _).trans dz.deriv
  have hq : q 0 ∈ Ioo (a^2) (b^2) := by
    rw [q0]
    constructor <;> nlinarith
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp
    (cq0.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq))
  obtain ⟨r,hr,hlt⟩ := exists_between (lt_min hs hR)
  obtain ⟨hrs,hrR⟩ := lt_min_iff.mp hlt
  have hqr (y : ℝ) (hy : |y| ≤ r) : q y * y = F y ∧ a^2 < q y ∧ q y < b^2 := by
    have hm : y ∈ Metric.ball (0 : ℝ) s := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy.trans_lt hrs
    refine ⟨?_,hsub hm⟩
    by_cases h : y = 0
    · simp [h,z]
    · rw [show q y = slope F 0 y from dslope_of_ne _ h, slope_def_field, z, sub_zero,
        sub_zero, div_mul_cancel₀ _ h]
  have sub : Icc (-r) r ⊆ Ioo (-R) R :=
    fun _ h => ⟨(neg_lt_neg hrR).trans_le h.1,h.2.trans_lt hrR⟩
  have cv : ContinuousOn V (Icc (-r) r) :=
    fun y hy => (d y (abs_lt.mpr (sub hy))).continuousAt.continuousWithinAt
  have left : StrictAntiOn V (Icc (-r) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (cv.mono (Icc_subset_Icc le_rfl hr.le)) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hm := abs_le.mpr ⟨hy.1.le,hy.2.le.trans hr.le⟩
    obtain ⟨he,hp,_⟩ := hqr y hm
    rw [(d y (hm.trans_lt hrR)).deriv,← he]
    exact mul_neg_of_pos_of_neg ((sq_nonneg a).trans_lt hp) hy.2
  have right : StrictMonoOn V (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (cv.mono (Icc_subset_Icc (neg_nonpos.mpr hr.le) le_rfl)) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hm := abs_le.mpr ⟨(neg_nonpos.mpr hr.le).trans hy.1.le,hy.2.le⟩
    obtain ⟨he,hp,_⟩ := hqr y hm
    rw [(d y (hm.trans_lt hrR)).deriv,← he]
    exact mul_pos ((sq_nonneg a).trans_lt hp) hy.1
  have barrier : V 0 < min (V (-r)) (V r) :=
    lt_min (left (left_mem_Icc.mpr (neg_nonpos.mpr hr.le))
      (right_mem_Icc.mpr (neg_nonpos.mpr hr.le)) (neg_neg_of_pos hr))
      (right (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr)
  have cv0 := (d 0 (by simpa using hR)).continuousAt
  obtain ⟨s',hs',hb⟩ := Metric.mem_nhds_iff.mp
    (cv0.preimage_mem_nhds (gt_mem_nhds barrier))
  refine ⟨r,min s' r,hr,hrR,lt_min hs' hr,min_le_right _ _,q,cq.mono sub,hqr,?_⟩
  intro h hn hh
  obtain ⟨hh',hhr⟩ := lt_min_iff.mp hh
  have hlow : V h < min (V (-r)) (V r) :=
    hb (show h ∈ Metric.ball (0 : ℝ) s' by simpa [Metric.mem_ball,Real.dist_eq] using hh')
  refine ⟨?_,lt_min_iff.mp hlow⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hn) with hl|hl
  · exact left ⟨(abs_lt.mp hhr).1.le,hl.le⟩ (right_mem_Icc.mpr (neg_nonpos.mpr hr.le)) hl
  · exact right (left_mem_Icc.mpr hr.le) ⟨hl.le,(abs_lt.mp hhr).2.le⟩ hl

end
end Arche.Lessons.Astra.AnaRates1.Well
