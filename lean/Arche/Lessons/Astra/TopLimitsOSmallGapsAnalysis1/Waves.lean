import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis1.Waves

open Set Filter
open scoped Topology

noncomputable section

abbrev unit : Set ℝ := Icc 0 1

def Slope (f : ℝ → ℝ) : Prop :=
  ContinuousOn f unit ∧ MapsTo f unit unit ∧ f 0 = 0 ∧ f 1 = 1

def Matching (f g : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, Slope p ∧ Slope q ∧ ∀ t ∈ unit, f (p t) = g (q t)

def plateau (s : ℝ) : ℝ :=
  if s ≤ 1 / 3 then 3 * s / 2 else if s ≤ 2 / 3 then 1 / 2 else (3 * s - 1) / 2

def waves (t : ℝ) : ℝ :=
  if t < 1 / 2 then 1 / 2 - (1 / 2 - t) * Real.cos (Real.pi / (1 / 2 - t)) else t

private theorem plateau_continuous : Continuous plateau := by
  have middle : Continuous (fun s : ℝ => if s ≤ 2 / 3 then 1 / 2 else (3 * s - 1) / 2) := by
    refine continuous_const.if_le (by fun_prop) continuous_id continuous_const ?_
    intro x h
    change x = (2 : ℝ) / 3 at h
    norm_num [h]
  exact (by fun_prop : Continuous (fun s : ℝ => 3 * s / 2)).if_le middle
    continuous_id continuous_const (fun x hx => by
      change x = (1 : ℝ) / 3 at hx
      norm_num [hx])

private theorem plateau_slope : Slope plateau := by
  refine ⟨plateau_continuous.continuousOn, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    unfold plateau
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  · norm_num [plateau]
  · norm_num [plateau]

private theorem below_plateau {x : ℝ} (h : plateau x < 1 / 2) : x < 1 / 3 := by
  unfold plateau at h
  split_ifs at h <;> linarith

private theorem above_plateau {x : ℝ} (h : 1 / 2 < plateau x) : 2 / 3 < x := by
  unfold plateau at h
  split_ifs at h <;> linarith

theorem wave_bound (t : ℝ) : |waves t - 1 / 2| ≤ |t - 1 / 2| := by
  by_cases ht : t < 1 / 2
  · rw [waves, ite_eq_left ht, show (1 / 2 - (1 / 2 - t) * Real.cos (Real.pi / (1 / 2 - t))) - 1 / 2 =
        -((1 / 2 - t) * Real.cos (Real.pi / (1 / 2 - t))) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 : ℝ) / 2 - t),
      abs_of_nonpos (by linarith : t - (1 : ℝ) / 2 ≤ 0)]
    nlinarith [Real.abs_cos_le_one (Real.pi / (1 / 2 - t))]
  · rw [waves, ite_eq_right ht]

private theorem waves_at_half : waves (1 / 2) = 1 / 2 := by norm_num [waves]

private theorem waves_continuous : Continuous waves := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · have hne : (1 : ℝ) / 2 - t ≠ 0 := by linarith
    have hc : ContinuousAt (fun x : ℝ =>
        1 / 2 - (1 / 2 - x) * Real.cos (Real.pi / (1 / 2 - x))) t := by fun_prop
    apply hc.congr
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact (ite_eq_left hx).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [waves_at_half, Real.dist_eq]
    exact (wave_bound x).trans_lt (by simpa only [Real.dist_eq] using hx)
  · apply continuousAt_id.congr
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (ite_eq_right (not_lt_of_gt hx)).symm

private theorem waves_slope : Slope waves := by
  refine ⟨waves_continuous.continuousOn, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    by_cases h : t < 1 / 2
    · have hbound := wave_bound t
      rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hbound
      obtain ⟨hbelow, habove⟩ := abs_le.mp hbound
      exact ⟨by linarith, by linarith⟩
    · simpa only [waves, ite_eq_right h] using (show t ∈ unit from ⟨ht0, ht1⟩)
  · rw [waves, ite_eq_left (by norm_num), show Real.pi / (1 / 2 - 0) = 2 * Real.pi by ring,
      Real.cos_two_pi]
    norm_num
  · norm_num [waves]

def sample (n : ℕ) : ℝ := 1 / 2 - 1 / (n : ℝ)

theorem wave_sample (n : ℕ) (hn : 3 ≤ n) :
    waves (sample n) = 1 / 2 - (-1 : ℝ) ^ n / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : sample n < 1 / 2 := sub_lt_self _ (one_div_pos.mpr hn')
  have he : (1 : ℝ) / 2 - sample n = 1 / (n : ℝ) := by unfold sample; ring
  rw [waves, ite_eq_left hs, he, show Real.pi / (1 / (n : ℝ)) = n * Real.pi by
      field_simp [hn'.ne'], Real.cos_nat_mul_pi]
  ring

private theorem first_hit {q : ℝ → ℝ} (hq : Slope q) :
    ∃ ℓ : ℝ, IsLeast {x : ℝ | x ∈ unit ∧ q x = 1 / 2} ℓ := by
  let Q : unit → ℝ := fun x => q x
  have hQ : Continuous Q := hq.1.domRestrict
  have : CompactSpace unit := isCompact_iff_compactSpace.mp isCompact_Icc
  have compact : IsCompact (Q ⁻¹' ({1 / 2} : Set ℝ)) := (isClosed_singleton.preimage hQ).isCompact
  have eq : Subtype.val '' (Q ⁻¹' ({1 / 2} : Set ℝ)) =
      {x : ℝ | x ∈ unit ∧ q x = 1 / 2} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, mem_singleton_iff.mp hy⟩
    · rintro ⟨hx, hqx⟩
      exact ⟨⟨x, hx⟩, mem_singleton_iff.mpr hqx, rfl⟩
  have hit : (1 / 2 : ℝ) ∈ q '' unit := intermediate_value_Icc (by norm_num) hq.1 (by
    rw [hq.2.2.1, hq.2.2.2]
    exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨x, hx, hqx⟩ := hit
  rw [← eq]
  exact (compact.image continuous_subtypeVal).exists_isLeast
    (by rw [eq]; exact ⟨x, hx, hqx⟩)

private theorem before_hit {q : ℝ → ℝ} (hq : Slope q) {ℓ : ℝ}
    (hℓ : IsLeast {x : ℝ | x ∈ unit ∧ q x = 1 / 2} ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμℓ : μ < ℓ) : q μ < 1 / 2 := by
  by_contra! h
  have hle : μ ≤ 1 := hμℓ.le.trans hℓ.1.1.2
  have hc : ContinuousOn q (Icc 0 μ) :=
    hq.1.mono fun _ hy => ⟨hy.1, hy.2.trans hle⟩
  have hit : (1 / 2 : ℝ) ∈ q '' Icc 0 μ := intermediate_value_Icc hμ0 hc
    ⟨hq.2.2.1.symm ▸ (by norm_num : (0 : ℝ) ≤ 1 / 2), h⟩
  obtain ⟨y, hy, eq⟩ := hit
  exact hμℓ.not_ge ((hℓ.2 ⟨⟨hy.1, hy.2.trans hle⟩, eq⟩).trans hy.2)

private theorem arbitrarily_near_opposite_waves {q : ℝ → ℝ} (hq : Slope q) :
    ∃ ℓ ∈ unit, ∀ δ > 0, ∃ tLow ∈ unit, ∃ tHigh ∈ unit,
      dist tLow ℓ < δ ∧ dist tHigh ℓ < δ ∧ waves (q tLow) < 1 / 2 ∧ 1 / 2 < waves (q tHigh) := by
  obtain ⟨ℓ, hℓ⟩ := first_hit hq
  have hℓI := hℓ.1.1
  have hℓq := hℓ.1.2
  have hℓ0 : 0 < ℓ := by
    by_contra! h
    have eq : ℓ = 0 := le_antisymm h hℓI.1
    rw [eq, hq.2.2.1] at hℓq
    norm_num at hℓq
  refine ⟨ℓ, hℓI, fun δ hδ => ?_⟩
  let μ : ℝ := max 0 (ℓ - δ / 2)
  have hμ0 : 0 ≤ μ := le_max_left _ _
  have hμℓ : μ < ℓ := max_lt hℓ0 (by linarith)
  have gap : 0 < 1 / 2 - q μ := sub_pos.mpr (before_hit hq hℓ hμ0 hμℓ)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt gap
  let m := k + 2
  have subI : Icc μ ℓ ⊆ unit := fun _ hy =>
    ⟨hμ0.trans hy.1, hy.2.trans hℓI.2⟩
  have near (x : ℝ) (hx : x ∈ Icc μ ℓ) : dist x ℓ < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1, show ℓ - δ / 2 ≤ μ from le_max_right _ _]
  have hits (n : ℕ) (hn : m ≤ n) : ∃ t ∈ Icc μ ℓ, q t = sample n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn : (k : ℝ) + 1 ≤ n := by
      exact_mod_cast (show k + 1 ≤ n by omega)
    have small := (one_div_le_one_div_of_le (by positivity : 0 < (k : ℝ) + 1) hkn).trans_lt hk
    have h : sample n ∈ Icc (q μ) (q ℓ) := by
      rw [hℓq]
      unfold sample
      constructor <;> linarith [one_div_pos.mpr hn']
    exact intermediate_value_Icc hμℓ.le (hq.1.mono subI) h
  obtain ⟨tLow, htLow, hqLow⟩ := hits (2 * m) (by omega)
  obtain ⟨tHigh, htHigh, hqHigh⟩ := hits (2 * m + 1) (by omega)
  refine ⟨tLow, subI htLow, tHigh, subI htHigh, near _ htLow, near _ htHigh, ?_, ?_⟩
  · have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hqLow, wave_sample _ (by omega), heven]
    exact sub_lt_self _ (by positivity)
  · have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hqHigh, wave_sample _ (by omega), hodd, neg_div, sub_neg_eq_add]
    exact lt_add_of_pos_right _ (by positivity)

theorem witness : Slope plateau ∧ Slope waves ∧ ¬ Matching plateau waves := by
  refine ⟨plateau_slope, waves_slope, ?_⟩
  rintro ⟨p, q, hp, hq, match_height⟩
  obtain ⟨ℓ, hℓ, alternation⟩ := arbitrarily_near_opposite_waves hq
  obtain ⟨δ, hδ, close⟩ := Metric.continuousWithinAt_iff.mp (hp.1 ℓ hℓ) (1 / 6) (by norm_num)
  obtain ⟨tLow, htLow, tHigh, htHigh, nearLow, nearHigh, low, high⟩ := alternation δ hδ
  rcases le_total (p ℓ) (1 / 2) with h | h
  · have far := above_plateau (match_height tHigh htHigh ▸ high)
    have hnear := close htHigh nearHigh
    rw [Real.dist_eq] at hnear
    linarith [(abs_lt.mp hnear).2]
  · have far := below_plateau (match_height tLow htLow ▸ low)
    have hnear := close htLow nearLow
    rw [Real.dist_eq] at hnear
    linarith [(abs_lt.mp hnear).1]

end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis1.Waves
