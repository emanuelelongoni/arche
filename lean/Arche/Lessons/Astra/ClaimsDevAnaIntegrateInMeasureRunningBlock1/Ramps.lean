import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Ramps
noncomputable section
open Set Filter Topology MeasureTheory

def ramp (n : ℕ) (x : ℝ) := min 1 (max 0 (2*n*(x-1/2)))
def step := (Ioi (1/2 : ℝ)).indicator (fun _ => (1:ℝ))
abbrev U := Icc (0:ℝ) 1

lemma cont (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop

lemma bounds (n : ℕ) (x : ℝ) : ramp n x ∈ U :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma left (n : ℕ) {x : ℝ} (hx : x ≤ 1/2) : ramp n x = 0 := by
  rw [ramp,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)),
    min_eq_right zero_le_one]

lemma right {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) {x : ℝ}
    (hx : 1/2 + 1/(2*n:ℝ) ≤ x) : ramp m x = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  have ha := (div_le_iff₀ (by positivity : 0 < (2*n:ℝ))).mp (show 1/(2*n:ℝ) ≤ x - 1/2 by linarith)
  have b : (n:ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 ≤ x-1/2 := by linarith [show 0 ≤ 1/(2*n:ℝ) by positivity]
  nlinarith

lemma distance {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    (∫ x in U, |ramp n x - ramp m x|) ≤ 1/(2*n:ℝ) := by
  let A := Icc (1/2:ℝ) (1/2 + 1/(2*n:ℝ))
  have hA : A ⊆ U := by
    have p : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine Icc_subset_Icc (by norm_num) ?_
    have he : 1/(2*n:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hf : IntegrableOn (fun x => |ramp n x - ramp m x|) U :=
    ((cont n).sub (cont m)).abs.continuousOn.integrableOn_Icc
  have hi : IntegrableOn (A.indicator (fun _ => (1:ℝ))) U :=
    (continuous_const.continuousOn.integrableOn_Icc (μ := volume)).indicator measurableSet_Icc
  refine (integral_mono hf hi ?_).trans_eq ?_
  · intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact abs_le.mpr ⟨by linarith [(bounds n x).1,(bounds m x).2],
        by linarith [(bounds n x).2,(bounds m x).1]⟩
    · rw [indicator_of_notMem hx]
      rcases le_or_gt x (1/2) with hl | hl
      · simp [left n hl,left m hl]
      · have hr := le_of_not_ge (fun h => hx ⟨hl.le,h⟩)
        simp [right hn le_rfl hr,right hn hm hr]
  · rw [setIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_right hA,
      setIntegral_const,smul_eq_mul,mul_one]
    simp [A,Real.volume_real_Icc]

lemma pointwise (x : ℝ) : Tendsto (fun n => ramp n x) atTop (𝓝 (step x)) := by
  rcases le_or_gt x (1/2) with hx | hx
  · rw [step,indicator_of_notMem (show x ∉ Ioi (1/2:ℝ) from not_lt.mpr hx)]
    simp [left _ hx]
  · rw [step,indicator_of_mem (show x ∈ Ioi (1/2:ℝ) from hx)]
    have h : Tendsto (fun n : ℕ => 1/(2*n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hn he
    exact (right hn le_rfl (show 1/2 + 1/(2*n:ℝ) ≤ x by linarith)).symm

lemma no_limit (g : ℝ → ℝ) (hg : ContinuousOn g U) :
    ¬ Tendsto (fun n => ∫ x in U, |ramp n x - g x|) atTop (𝓝 0) := by
  intro h
  have gi : IntegrableOn g U := hg.integrableOn_Icc
  have one : IntegrableOn (fun _ => (1:ℝ)) U := continuousOn_const.integrableOn_Icc
  have st : IntegrableOn step U := one.indicator measurableSet_Ioi
  have dt : Tendsto (fun n => ∫ x in U, |ramp n x - g x|) atTop
      (𝓝 (∫ x in U, |step x - g x|)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 1 + |g x|)
    · intro n
      exact (((cont n).continuousOn.sub hg).abs.integrableOn_Icc).aestronglyMeasurable
    · exact one.add gi.abs
    · intro n
      refine .of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add_left (by
        rw [abs_of_nonneg (bounds n x).1]
        exact (bounds n x).2) _)
    · exact .of_forall fun x => ((pointwise x).sub tendsto_const_nhds).abs
  have eq : step =ᵐ[volume.restrict U] g := by
    have e := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (st.sub gi).abs).mp
      (tendsto_nhds_unique dt h)
    filter_upwards [e] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  have l : Icc (0:ℝ) (1/2) ⊆ U := Icc_subset_Icc le_rfl (by norm_num)
  have r : Icc (1/2:ℝ) 1 ⊆ U := Icc_subset_Icc (by norm_num) le_rfl
  have a : g =ᵐ[volume.restrict (Icc (0:ℝ) (1/2))] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset l eq,ae_restrict_mem measurableSet_Icc]
      with x hx hx'
    exact hx.symm.trans (indicator_of_notMem (not_lt.mpr hx'.2) _)
  have b : g =ᵐ[volume.restrict (Icc (1/2:ℝ) 1)] fun _ => 1 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans r) eq,
      ae_restrict_mem measurableSet_Ioc] with x hx hx'
    exact hx.symm.trans (indicator_of_mem hx'.1 _)
  have aa := Measure.eqOn_Icc_of_ae_eq volume (by norm_num) a (hg.mono l) continuousOn_const
  have bb := Measure.eqOn_Icc_of_ae_eq volume (by norm_num) b (hg.mono r) continuousOn_const
  exact zero_ne_one ((aa (show (1/2:ℝ) ∈ Icc 0 (1/2) by norm_num)).symm.trans
    (bb (show (1/2:ℝ) ∈ Icc (1/2) 1 by norm_num)))

theorem certificate :
    (∀ n m : ℕ, 1 ≤ n → n ≤ m → (∫ x in U, |ramp n x - ramp m x|) ≤ 1/(2*n:ℝ)) ∧
    ¬ ∃ g : ℝ → ℝ, ContinuousOn g U ∧
      Tendsto (fun n => ∫ x in U, |ramp n x - g x|) atTop (𝓝 0) :=
  ⟨fun _ _ => distance, fun ⟨g,hg,h⟩ => no_limit g hg h⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Ramps
