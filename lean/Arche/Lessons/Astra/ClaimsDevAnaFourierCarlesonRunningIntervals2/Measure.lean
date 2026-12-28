import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Measure

open MeasureTheory Filter Set Topology

theorem which_have_length_zero :
    volume (range fun p : ℤ × ℕ => (p.1 : ℝ) / 10^p.2) = 0 ∧
    volume {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ Irrational x} = 1 ∧
    volume (range fun p : ℤ × ℤ => (p.1 : ℝ) + p.2 * Real.sqrt 2) = 0 ∧
    0 < volume (⋃ k : ℕ, ⋃ (_ : 0 < k), Icc (k:ℝ) (k + 1 / (20 * (k:ℝ)))) := by
  refine ⟨(countable_range _).measure_zero _, ?_, (countable_range _).measure_zero _, ?_⟩
  · change volume (Ioo (0:ℝ) 1 \ range ((↑) : ℚ → ℝ)) = 1
    rw [measure_sdiff_null ((countable_range _).measure_zero _),Real.volume_Ioo]
    norm_num
  · refine lt_of_lt_of_le ?_ (measure_mono (subset_iUnion_of_subset 1
      (subset_iUnion_of_subset (by decide : 0 < (1:ℕ)) (Subset.rfl))))
    rw [Real.volume_Icc]
    norm_num

lemma decay {E : Type*} [NormedAddCommGroup E] (f : ℕ → ℝ → E)
    (hi : ∀ k : ℕ, 0 < k → IntegrableOn (fun x => ‖f k x‖^2) (Icc (0:ℝ) 1))
    (hb : ∀ k : ℕ, 0 < k → (∫ x in Icc (0:ℝ) 1, ‖f k x‖^2) ≤ 1 / (k:ℝ)^2) :
    ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), Tendsto (fun k => f k x) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let g := fun (k : ℕ) (x : ℝ) => ‖f (k+1) x‖^2
  have gi (k : ℕ) : Integrable (g k) μ := hi (k+1) (by omega)
  have gp (k : ℕ) (x : ℝ) : 0 ≤ g k x := sq_nonneg _
  have hs : Summable (fun k => ∫ x, g k x ∂μ) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (gp k))
      (fun k => hb (k+1) (by omega))
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  have fin : (∫⁻ x, ∑' k, ENNReal.ofReal (g k x) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun k => (gi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    convert hs.tsum_ofReal_ne_top using 2
    funext k
    exact (ofReal_integral_eq_lintegral_ofReal (gi k) (Eventually.of_forall (gp k))).symm
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k =>
    (gi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal) fin] with x hx
  have h : Summable (fun k => g k x) := by
    simpa only [ENNReal.toReal_ofReal (gp _ _)] using ENNReal.summable_toReal hx.ne
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def,g,Real.sqrt_sq] using
    (Real.continuous_sqrt.tendsto 0).comp h.tendsto_atTop_zero

/-- At indices 2^m through 2^(m+1)−1 sweep all the dyadic intervals
of length 1/2^m once, at height 1/2. -/
noncomputable def sweep (k : ℕ) : ℝ → ℝ :=
  let d := (2:ℕ) ^ Nat.log 2 k
  let a := ((k-d:ℕ) : ℝ)
  (Ico (a / d) ((a+1) / d)).indicator (fun _ => 1/2)

lemma sweep_size (k : ℕ) (hk : 0 < k) :
    IntegrableOn (fun x => ‖sweep k x‖^2) (Icc (0:ℝ) 1) ∧
    (∫ x in Icc (0:ℝ) 1, ‖sweep k x‖^2) ≤ 1 / (k:ℝ) := by
  let d := (2:ℕ) ^ Nat.log 2 k
  let a := ((k-d:ℕ) : ℝ)
  let s := Ico (a / d) ((a+1) / d)
  have hd : 0 < (d:ℝ) := by unfold d; positivity
  have h : (fun x => ‖sweep k x‖^2) = s.indicator (fun _ => (1:ℝ)/4) := by
    funext x
    change ‖s.indicator (fun _ => (1:ℝ)/2) x‖ ^ 2 = _
    by_cases h : x ∈ s <;> norm_num [Set.indicator,h]
  have hi : Integrable (fun x => ‖sweep k x‖^2) := by
    rw [h,integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  refine ⟨hi.integrableOn, (setIntegral_le_integral hi
    (Eventually.of_forall fun x => sq_nonneg _)).trans ?_⟩
  rw [h,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul]
  have he : (a+1)/d - a/d = 1/(d:ℝ) := by ring
  rw [Real.volume_real_Ico,he,max_eq_left (by positivity)]
  have hk' : (k:ℝ) < (d:ℝ) * 2 := by
    exact_mod_cast (show k < d * 2 by
      simpa [d,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
  field_simp
  linarith

lemma sweep_hit {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ¬ Tendsto (fun k => sweep k x) atTop (𝓝 0) := by
  intro lim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let d : ℕ := 2^N
  have hd : (0:ℝ) < d := by unfold d; positivity
  let j : ℕ := ⌊x * d⌋₊
  have j0 := mul_nonneg hx.1 hd.le
  have hj : j < d := (Nat.floor_lt j0).mpr (mul_lt_of_lt_one_left hd hx.2)
  have he : Nat.log 2 (d+j) = N := Nat.log_eq_of_pow_le_of_lt_pow
    (Nat.le_add_right _ _) (by rw [pow_succ]; change d+j < d*2; omega)
  have hn : N ≤ d + j := (Nat.lt_two_pow_self (n := N)).le.trans (Nat.le_add_right _ _)
  have hmem : x ∈ Ico (j / (d:ℝ)) (((j:ℝ)+1) / d) :=
    ⟨(div_le_iff₀ hd).mpr (Nat.floor_le j0), (lt_div_iff₀ hd).mpr (Nat.lt_floor_add_one _)⟩
  have hs : sweep (d+j) x = 1/2 := by
    simp only [sweep,he,show 2 ^ N = d from rfl,Nat.add_sub_cancel_left]
    exact indicator_of_mem hmem _
  exact (show sweep (d+j) x < 1/2 from hN _ hn).ne hs

theorem small_in_the_mean {E : Type*} [NormedAddCommGroup E] :
    (∀ f : ℕ → ℝ → E,
      (∀ k : ℕ, 0 < k → IntegrableOn (fun x => ‖f k x‖^2) (Icc (0:ℝ) 1)) →
      (∀ k : ℕ, 0 < k → (∫ x in Icc (0:ℝ) 1, ‖f k x‖^2) ≤ 1 / (k:ℝ)^2) →
      ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), Tendsto (fun k => f k x) atTop (𝓝 0)) ∧
    (∃ g : ℕ → ℝ → ℝ,
      (∀ k : ℕ, 0 < k → IntegrableOn (fun x => ‖g k x‖^2) (Icc (0:ℝ) 1) ∧
        (∫ x in Icc (0:ℝ) 1, ‖g k x‖^2) ≤ 1 / (k:ℝ)) ∧
      ¬ (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), Tendsto (fun k => g k x) atTop (𝓝 0))) := by
  refine ⟨decay, sweep, sweep_size, fun h => ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at h
  have hz : volume (Ico (0:ℝ) 1) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    exact fun x hx he => sweep_hit hx (he (Ico_subset_Icc_self hx))
  norm_num [Real.volume_Ico] at hz

end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Measure
