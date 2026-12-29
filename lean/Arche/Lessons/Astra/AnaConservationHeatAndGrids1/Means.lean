import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

variable {d Λ : ℝ}

def prim (w : State) (x : ℝ) := ∫ y in (0:ℝ)..x, w y
def avg (d : ℝ) (w : State) (x : ℝ) := (∫ y in Ioc (0:ℝ) d, w (x+y))/d

lemma prim_sub (hw : Data M w) (x y : ℝ) :
    prim w x - prim w y = ∫ s in y..x, w s := by
  unfold prim
  linarith [intervalIntegral.integral_add_adjacent_intervals (hw.interval 0 y) (hw.interval y x)]

lemma prim_lip (hw : Data M w) : Lip M (prim w) := by
  refine ⟨hw.nonneg,fun x y => ?_⟩
  rw [prim_sub hw]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := w) (a := y) (b := x) fun s _ => hw.bd s

lemma avg_eq (hw : Data M w) (hd : 0 < d) (x : ℝ) :
    avg d w x = (prim w (x+d) - prim w x)/d := by
  rw [avg,prim_sub hw,← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_comp_add_left,add_zero]

lemma avg_bounds (hw : Data M w) (hd : 0 < d) {a b : ℝ}
    (h : ∀ᵐ x, a ≤ w x ∧ w x ≤ b) (x : ℝ) :
    a ≤ avg d w x ∧ avg d w x ≤ b := by
  have h' := (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae h
  have hk : ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) d), a ≤ w (x+y) ∧ w (x+y) ≤ b :=
    ae_restrict_of_ae h'
  have hi : IntegrableOn (fun y => w (x+y)) (Ioc (0:ℝ) d) :=
    (hw.pre (measurable_const.add measurable_id)).int (by simp)
  have hconst (c : ℝ) : ∫ _y in Ioc (0:ℝ) d, c = c*d := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hd.le,sub_zero,smul_eq_mul,mul_comm]
  rw [avg,le_div_iff₀ hd,div_le_iff₀ hd,← hconst a,← hconst b]
  exact ⟨integral_mono_ae (integrableOn_const (by simp)) hi (hk.mono fun _ h => h.1),
    integral_mono_ae hi (integrableOn_const (by simp)) (hk.mono fun _ h => h.2)⟩

lemma avg_lip (hw : Data M w) (hd : 0 < d) : Lip (2*M/d) (avg d w) := by
  have hm := hw.nonneg
  refine ⟨by positivity,fun x y => ?_⟩
  rw [avg_eq hw hd,avg_eq hw hd,← sub_div,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have h := (prim_lip hw).le (x+d) (y+d)
  rw [add_sub_add_right_eq_sub] at h
  linarith [(prim_lip hw).le x y]

lemma avg_data (hw : Data M w) (hd : 0 < d) : Data M (avg d w) := by
  have L := avg_lip hw hd
  have ht : LipschitzWith ⟨2*M/d,L.nn⟩ (avg d w) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      rw [Real.dist_eq,Real.dist_eq]; exact L.le x y
  exact ⟨ht.continuous.measurable, fun x => abs_le.mpr
    (avg_bounds hw hd (ae_of_all _ fun t => hw.mem t) x)⟩

/-- Average the translation bound on a cell of width d. The left
endpoint slides with x, so no cells at the ends need trimming. -/
theorem error (hw : Data M w) (hd : 0 < d) {K : ℝ}
    (h : ∀ y ∈ Ioc 0 d, D R (fun x => w (x+y)) w ≤ K) :
    D R (avg d w) w ≤ K := by
  let G := fun x y => |w (x+y) - w x|
  have hg : Data (M+M) (Function.uncurry G) :=
    (hw.pre (measurable_fst.add measurable_snd)).gap (hw.pre measurable_fst)
  have hi := hg.int (fin_box R d)
  rw [IntegrableOn,box,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  have aux (x : ℝ) : |avg d w x - w x| ≤ (∫ y in Ioc 0 d, G x y) / d := by
    have hm : IntegrableOn (fun y => w (x+y)) (Ioc (0:ℝ) d) :=
      (hw.pre (measurable_const.add measurable_id)).int (by simp)
    have e : avg d w x - w x = (∫ y in Ioc (0:ℝ) d, w (x+y)-w x)/d := by
      rw [avg,integral_sub hm (integrableOn_const (by simp)),setIntegral_const,
        Real.volume_real_Ioc_of_le hd.le,sub_zero,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ hd.ne']
    rw [e,abs_div,abs_of_pos hd]
    have q := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) d)) (fun y => w (x+y)-w x)
    exact div_le_div_of_nonneg_right q hd.le
  calc
    _ ≤ ∫ x in I R, (∫ y in Ioc 0 d, G x y) / d := by
      exact integral_mono (((avg_data hw hd).gap hw).intI _)
        (hi.integral_prod_left.div_const d) aux
    _ = (∫ y in Ioc 0 d, D R (fun x => w (x+y)) w) / d := by
      rw [integral_div,integral_integral_swap hi]; rfl
    _ ≤ (∫ _y in Ioc (0:ℝ) d, K) / d := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact integral_mono_ae hi.integral_prod_right (integrableOn_const (by simp))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ h))
    _ = K := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hd.le,sub_zero,smul_eq_mul,
        mul_div_cancel_left₀ _ hd.ne']

lemma shifts (hw : Data M w) (R : ℝ) :
    Tendsto (fun y => D R (fun x => w (x+y)) w) (𝓝 0) (𝓝 0) := by
  let W : Field := fun p => w p.1
  let K := Icc (-R) R ×ˢ Icc (0:ℝ) 1
  have hw' : Data M W := hw.pre measurable_fst
  have e := Doubling.shift_local hw'.meas hw'.bd (K := K) (isCompact_Icc.prod isCompact_Icc)
  have ey : Tendsto (fun y : ℝ => (y,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine (e.comp ey).congr fun y => ?_
  have hi := ((hw'.pre (measurable_id.add_const (y,(0:ℝ)))).gap hw').int
    (μ := volume) (s := K) (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  simp only [id_eq] at hi
  change (∫ p in K, |W (p + (y,0)) - W p|) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hi]
  change (∫ _t in Icc (0:ℝ) 1, (∫ x in Icc (-R) R, |w (x+y) - w x|)) = _
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),sub_zero,one_smul,
    integral_Icc_eq_integral_Ioc]
  rfl

theorem converge (hw : Data M w) (R : ℝ) :
    Tendsto (fun d => D R (avg d w) w) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhds_nhds.mp (shifts hw R) (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with d hd hd'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (D_nn _ _ _)]
  refine lt_of_le_of_lt (error hw hd ?_) (half_lt_self hε)
  intro y hy
  have s := h (show dist y 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos hy.1]; exact hy.2.trans_lt hd')
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (D_nn _ _ _)] at s
  exact s.le

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means
