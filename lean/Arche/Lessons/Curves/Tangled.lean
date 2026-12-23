import Mathlib
import Arche.Lessons.Curves.Crofton

namespace Arche.Lessons.Curves.Tangled
open Set MeasureTheory Real Crofton
open scoped ENNReal
noncomputable section

def offsets (c : ℂ) (θ : ℝ) := Icc (proj θ c - 1) (proj θ c + 1)

lemma offsetVolume (c : ℂ) (θ : ℝ) : volume (offsets c θ) = 2 := by
  rw [offsets,volume_Icc]
  ring_nf
  norm_num

lemma lineVolume (c : ℂ) :
    (∫⁻ θ in Icc 0 π, volume (offsets c θ)) = ENNReal.ofReal (2*π) := by
  simp_rw [offsetVolume]
  rw [setLIntegral_const,volume_Icc,sub_zero,ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma inside {z c : ℂ} (h : ‖z-c‖ ≤ 1) (θ : ℝ) : proj θ z ∈ offsets c θ := by
  have he : proj θ z - proj θ c = proj θ (z-c) := by
    simp [proj]
    ring
  have hb : |proj θ z - proj θ c| ≤ 1 := by
    rw [he,polar,abs_mul,abs_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans h
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

variable {a b : ℝ} {γ : ℝ → ℂ} {c : ℂ}

lemma outside (hc : ∀ t ∈ Icc a b, ‖γ t - c‖ ≤ 1)
    {θ p : ℝ} (hp : p ∉ offsets c θ) : hits γ a b θ p = 0 := by
  have h : {x ∈ Icc a b | (proj θ ∘ γ) x = p} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,rfl⟩
    exact hp (inside (hc x hx) θ)
  unfold hits Crofton.multiplicity; rw [h]; simp

/-- x.geo.curves.tangled.solution. The mean is over the lines through the closed disc. -/
theorem average (hab : a < b) (V : ℝ → ℂ) (hg : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt γ (V x) x)
    (hc : ∀ t ∈ Icc a b, ‖γ t - c‖ ≤ 1) (hl : (∫ t in a..b, ‖V t‖) = 100) :
    (∫⁻ θ in Icc 0 π, ∫⁻ p in offsets c θ, hits γ a b θ p).toReal /
      (∫⁻ θ in Icc 0 π, volume (offsets c θ)).toReal = 100 / π ∧
      (31.8 : ℝ) < 100 / π := by
  have e (θ : ℝ) : (∫⁻ p in offsets c θ, hits γ a b θ p) = ∫⁻ p, hits γ a b θ p := by
    rw [← lintegral_indicator (show MeasurableSet (offsets c θ) from measurableSet_Icc)]
    apply lintegral_congr
    intro p
    by_cases h : p ∈ offsets c θ
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h,outside hc h]
  simp_rw [e]
  rw [crofton hab γ V hg hv hd,lineVolume,hl,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  constructor
  · ring
  rw [lt_div_iff₀ pi_pos]
  linarith [pi_lt_d4]

/-- x.geo.curves.tangled.solution. At least 32 distinct parameter values lie on one line. -/
theorem tangled (hab : a < b) (V : ℝ → ℂ) (hg : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt γ (V x) x)
    (hc : ∀ t ∈ Icc a b, ‖γ t - c‖ ≤ 1) (hl : (∫ t in a..b, ‖V t‖) = 100) :
    ∃ θ ∈ Ico 0 π, ∃ p : ℝ, 32 ≤ {t ∈ Icc a b | proj θ (γ t) = p}.encard := by
  by_contra! h
  have bound (θ) (ht : θ ∈ Ico 0 π) :
      (∫⁻ p, hits γ a b θ p) ≤ 31 * volume (offsets c θ) := by
    rw [← lintegral_indicator_const (show MeasurableSet (offsets c θ) from measurableSet_Icc)]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ offsets c θ
    · rw [indicator_of_mem hp]
      have he := h θ ht p
      change ENat.toENNReal {t ∈ Icc a b | proj θ (γ t) = p}.encard ≤ 31
      generalize {t ∈ Icc a b | proj θ (γ t) = p}.encard = k at *
      cases k using ENat.recTopCoe with
      | top => simp at he
      | coe n =>
        have hn : n ≤ 31 := by exact Nat.le_of_lt_succ (by exact_mod_cast he)
        exact_mod_cast (show (n : ℝ≥0∞) ≤ 31 by exact_mod_cast hn)
    rw [indicator_of_notMem hp,outside hc hp]
  have up : (∫⁻ θ in Ico 0 π, ∫⁻ p, hits γ a b θ p) ≤
      ∫⁻ _θ in Ico 0 π, (31 * 2 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ico (fun θ ht => by simpa [offsetVolume] using bound θ ht)
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc,crofton hab γ V hg hv hd,hl,
    setLIntegral_const,volume_Icc,sub_zero] at up
  have e : (31 * 2 : ℝ≥0∞) = ENNReal.ofReal 62 := by norm_num
  rw [e,← ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_le_ofReal_iff (by positivity)] at up
  linarith [pi_lt_d4]
end

end Arche.Lessons.Curves.Tangled
