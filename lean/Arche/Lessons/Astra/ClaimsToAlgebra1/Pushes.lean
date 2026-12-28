import Mathlib

namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Pushes
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

def admissible (g : ℝ → ℝ) := ContinuousOn g (Ici 0) ∧ ∀ t ∈ Ici (0:ℝ), |g t| ≤ 1

def gain (k : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 ≤ t), ⨆ g : ℝ → ℝ, ⨆ (_ : admissible g),
    ENNReal.ofReal |∫ s in 0..t, k (t-s)*g s|

variable {k : ℝ → ℝ} {t : ℝ}

lemma reverse (k g : ℝ → ℝ) (t : ℝ) :
    (∫ s in 0..t, k (t-s)*g s) = ∫ s in 0..t, k s*g (t-s) := by
  simpa only [sub_self,sub_zero,sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (fun s => k s*g (t-s)) (a := 0) (b := t) t)

lemma finiteTime (hc : ContinuousOn k (Ici 0)) (ht : 0 ≤ t) :
    ENNReal.ofReal (∫ s in 0..t, |k s|) = ∫⁻ s in Ioc 0 t, ENNReal.ofReal |k s| := by
  rw [intervalIntegral.integral_of_le ht]
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((hc.abs.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact Eventually.of_forall fun s => abs_nonneg _

lemma upper (hc : ContinuousOn k (Ici 0)) : gain k ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal |k s| := by
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun g => iSup_le fun hg => ?_
  rw [reverse]
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0))
  rw [← finiteTime hc ht]
  apply ENNReal.ofReal_le_ofReal
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  have h : ContinuousOn k (Icc 0 t) := hc.mono Icc_subset_Ici_self
  have hg' : ContinuousOn (fun s => g (t-s)) (Icc 0 t) :=
    hg.1.comp (continuousOn_const.sub continuousOn_id) fun _ hs => sub_nonneg.mpr hs.2
  apply intervalIntegral.integral_mono_on ht
    ((h.mul hg').abs.intervalIntegrable_of_Icc ht) (h.abs.intervalIntegrable_of_Icc ht)
  intro s hs
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg.2 _ (sub_nonneg.mpr hs.2))

lemma near (hc : ContinuousOn k (Ici 0)) (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ g, admissible g ∧ (∫ s in 0..t, |k s|) ≤ |∫ s in 0..t, k (t-s)*g s| + t*ε := by
  let r (s : ℝ) := k (max 0 (t-s))
  let g (s : ℝ) := r s / (|r s| + ε)
  have hr : Continuous r := hc.comp_continuous
    (by fun_prop : Continuous (fun s => max 0 (t-s))) (fun s => le_max_left 0 (t-s))
  have hg : Continuous g := hr.div (hr.abs.add continuous_const) (by intro; positivity)
  refine ⟨g, ⟨hg.continuousOn, fun s _ => ?_⟩, ?_⟩
  · unfold g
    rw [abs_div, abs_of_pos (show 0 < |r s| + ε by positivity), div_le_one (by positivity)]
    linarith
  rw [reverse]
  have h : ContinuousOn k (Icc 0 t) := hc.mono Icc_subset_Ici_self
  have hi : IntervalIntegrable (fun s => k s * g (t-s)) volume 0 t :=
    (h.mul (hg.comp (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable_of_Icc ht
  have e : (∫ s in 0..t, |k s|) ≤ ∫ s in 0..t, k s * g (t-s) + ε := by
    apply intervalIntegral.integral_mono_on ht (h.abs.intervalIntegrable_of_Icc ht)
      (hi.add intervalIntegrable_const)
    intro s hs
    simp only [g,r,sub_sub_cancel,max_eq_right hs.1]
    rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (k s), sq_nonneg ε]
  rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at e
  exact e.trans (add_le_add_left (le_abs_self _) _)

theorem certificate (k : ℝ → ℝ) (hc : ContinuousOn k (Ici 0)) :
    gain k = ∫⁻ s in Ioi 0, ENNReal.ofReal |k s| := by
  apply le_antisymm (upper hc)
  have eq : (Ioi (0:ℝ)) = ⋃ n : ℕ, Ioc (0:ℝ) n :=
    (iUnion_Ioc_eq_Ioi_self_iff.mpr fun x _ => exists_nat_ge x).symm
  rw [eq, setLIntegral_iUnion_of_directed]
  · refine iSup_le fun n => ?_
    have ht : 0 ≤ (n:ℝ) := by positivity
    rw [← finiteTime hc ht]
    by_cases h : gain k = ∞
    · simp [h]
    rw [ENNReal.ofReal_le_iff_le_toReal h]
    have lim : Tendsto (fun ε : ℝ => (gain k).toReal + n*ε) (𝓝[>] (0:ℝ)) (𝓝 (gain k).toReal) := by
      simpa [ContinuousWithinAt] using ((show Continuous (fun ε : ℝ => (gain k).toReal + n*ε) by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0))
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨g,hg,hg'⟩ := near hc ht he
    refine hg'.trans (add_le_add_left ((ENNReal.ofReal_le_iff_le_toReal h).mp ?_) _)
    exact le_iSup_of_le (n:ℝ) (le_iSup_of_le ht (le_iSup_of_le g (le_iSup_of_le hg le_rfl)))
  · intro i j
    exact ⟨max i j, Ioc_subset_Ioc_right (Nat.cast_le.mpr (le_max_left _ _)),
      Ioc_subset_Ioc_right (Nat.cast_le.mpr (le_max_right _ _))⟩

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Pushes
