import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.StageOrder

open Filter Set Topology

noncomputable def factor (h : ℝ) := 1 + h + h^2/2 + h^3/8

noncomputable def err (y h : ℝ) := y * Real.exp h - y * factor h

private theorem leading (y : ℝ) :
    Tendsto (fun h => err y h / h^3) (𝓝[>] 0) (𝓝 (y / 24)) := by
  have a := (Real.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero
  have b := ((a.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).add_const (1/24)).const_mul y
  rw [show y * (0 + 1/24) = y/24 by ring] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h0 : h ≠ 0 := (show 0 < h from hh).ne'
  norm_num [Finset.sum_range_succ, Nat.factorial, err, factor]
  field_simp
  ring

theorem three_questions (y T : ℝ) (hy : y ≠ 0) (hT : 0 < T) :
    Tendsto (fun h => err y h / h^3) (𝓝[>] 0) (𝓝 (y / 24)) ∧
    IsGreatest {p : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 T, |err y h| ≤ C * h ^ (p+1)} 2 := by
  have a := (leading y).abs
  refine ⟨leading y, ?_, ?_⟩
  · have he := a.eventually (gt_mem_nhds (lt_add_one |y/24|))
    obtain ⟨δ, hd, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    have hc : ContinuousOn (fun h => |err y h / h^3|) (Icc δ T) := by
      have hcont : Continuous (err y) := by unfold err factor; fun_prop
      exact (hcont.continuousOn.div (continuous_id.pow 3).continuousOn
        (fun h (hh : h ∈ Icc δ T) => pow_ne_zero 3 (hd.trans_le hh.1).ne')).abs
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
    refine ⟨max (|y/24| + 1) M, by positivity, fun h hh => ?_⟩
    rw [show (2:ℝ) + 1 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have hp := hh.1
    apply (div_le_iff₀ (pow_pos hp 3)).mp
    rw [← abs_of_pos (pow_pos hp 3), ← abs_div]
    rcases lt_or_ge h δ with hl | hl
    · exact le_max_of_le_left (le_of_lt (he ⟨hp, hl⟩))
    · exact le_max_of_le_right (hM (mem_image_of_mem _ ⟨hl, hh.2⟩))
  · rintro p ⟨C, -, hC⟩
    by_contra! h
    have hpos : 0 < p - 2 := by linarith
    have b := ((Real.continuousAt_rpow_const 0 (p - 2) (.inr hpos.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul C
    rw [Real.zero_rpow hpos.ne', mul_zero] at b
    have z : |y/24| ≤ 0 := by
      apply le_of_tendsto_of_tendsto a b
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)]
        with h hh hht
      have hp : 0 < h := hh
      rw [abs_div, abs_of_pos (pow_pos hp 3), div_le_iff₀ (pow_pos hp 3), mul_assoc,
        ← Real.rpow_natCast h 3, ← Real.rpow_add hp, show p - 2 + ((3:ℕ):ℝ) = p + 1 by push_cast; ring]
      exact hC h ⟨hp, (show h < T from hht).le⟩
    exact (abs_pos.mpr (div_ne_zero hy (by norm_num))).not_ge z

theorem method_order (T : ℝ) (hT : 0 < T) :
    (∀ y : ℝ, y ≠ 0 →
      Tendsto (fun h => err y h / h^3) (𝓝[>] 0) (𝓝 (y / 24)) ∧
      IsGreatest {p : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 T, |err y h| ≤ C * h ^ (p+1)} 2) ∧
    IsGreatest {p : ℝ | ∀ y : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 T,
      |err y h| ≤ C * h ^ (p+1)} 2 ∧
    (∀ h, err 0 h = 0) := by
  have zero : ∀ h, err 0 h = 0 := by simp [err]
  refine ⟨fun y hy => three_questions y T hy hT, ⟨?_, ?_⟩, zero⟩
  · intro y
    by_cases hy : y = 0
    · subst y
      refine ⟨1, one_pos, fun h hh => ?_⟩
      rw [zero, abs_zero, one_mul]
      exact Real.rpow_nonneg hh.1.le _
    exact (three_questions y T hy hT).2.1
  · intro p hp
    exact (three_questions 1 T one_ne_zero hT).2.2 (hp 1)

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.StageOrder
