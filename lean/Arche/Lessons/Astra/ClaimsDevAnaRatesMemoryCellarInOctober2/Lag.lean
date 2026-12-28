import Arche.Lessons.Astra.AnaRates1.Lag

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Lag

open Arche.Lessons.Astra.AnaRates1.Lag Real Set Filter
open scoped Topology
noncomputable section

/-- The outside wave is normalized to height one with a peak at time zero. -/
def phase (a ω : ℝ) := arctan (ω / a)
def delay (a ω : ℝ) := phase a ω / ω
def height (a ω : ℝ) := cos (phase a ω)

/-- The wave shifted by the stated time and scaled to the stated height
solves the equation, attracts every solution and peaks at the stated time. -/
def Response (a ω : ℝ) : Prop :=
  let y := fun t => height a ω * cos (ω * (t - delay a ω))
  Sol a ω y ∧
  (∀ x, Sol a ω x → Tendsto (fun t => x t - y t) atTop (𝓝 0)) ∧
  y (delay a ω) = height a ω ∧ (∀ t, y t ≤ height a ω) ∧
  0 < delay a ω ∧ delay a ω < (2*π/ω)/4

lemma response {a ω : ℝ} (ha : 0 < a) (hw : 0 < ω) : Response a ω := by
  have hd : phase a ω ∈ Ioo 0 (π/2) :=
    ⟨arctan_pos.mpr (div_pos hw ha), arctan_lt_pi_div_two _⟩
  obtain ⟨sol, _, conv, hc, shift, _, pos, lt, _⟩ :=
    certificate ha hw hd (tan_arctan _)
  have he : wave ω (phase a ω) = fun t => height a ω * cos (ω * (t - delay a ω)) :=
    funext shift
  rw [he] at sol conv
  exact ⟨sol, conv, by simp, fun t => mul_le_of_le_one_right hc.1.le (cos_le_one _), pos, lt⟩

theorem height_from_delay (a ω : ℝ) (ha : 0 < a) (hw : 0 < ω)
    (period : 2*π/ω = 24) (angle : phase a ω = 60 * π / 180) :
    Response a ω ∧ delay a ω = 4 ∧ 100 * height a ω = 50 := by
  refine ⟨response ha hw, ?_, ?_⟩
  · rw [delay, angle, div_eq_iff hw.ne']
    linarith [(div_eq_iff hw.ne').mp period]
  · rw [height, angle, show 60 * π / 180 = π/3 by ring, cos_pi_div_three]
    norm_num


theorem slower_thing (a b ω : ℝ) (hb : 0 < b) (h : b < a) (hw : 0 < ω) :
    Response a ω ∧ Response b ω ∧ phase a ω < phase b ω ∧
    delay a ω < delay b ω ∧ height b ω < height a ω := by
  have ha := hb.trans h
  have lt : phase a ω < phase b ω :=
    arctan_strictMono (div_lt_div_of_pos_left hw hb h)
  exact ⟨response ha hw, response hb hw, lt, div_lt_div_of_pos_right lt hw,
    cos_lt_cos_of_nonneg_of_le_pi_div_two (arctan_pos.mpr (div_pos hw ha)).le
      (arctan_lt_pi_div_two _).le lt⟩


/-- Realizability of a delay in the limiting annual wave. -/
def Possible (ω d : ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ Response a ω ∧ delay a ω = d

theorem possible_delays (ω w : ℝ) (hw : 0 < ω) (period : 2*π/ω = 12)
    (week : 0 < w) (short : w < 1/3) :
    (∀ d, Possible ω d ↔ 0 < d ∧ d < 3) ∧
    Possible ω w ∧ Possible ω (2 + 3*w) ∧ ¬ Possible ω 3 ∧ ¬ Possible ω 5 := by
  have range (d : ℝ) : Possible ω d ↔ 0 < d ∧ d < 3 := by
    constructor
    · rintro ⟨a, _, h, rfl⟩
      obtain ⟨_, _, _, _, pos, lt⟩ := h
      rw [period] at lt
      exact ⟨pos, by linarith⟩
    · rintro ⟨pos, lt⟩
      have lo : 0 < d * ω := mul_pos pos hw
      have hi : d * ω < π/2 := by
        linarith [(div_eq_iff hw.ne').mp period, mul_lt_mul_of_pos_right lt hw]
      have ht := lo.trans (Real.lt_tan lo hi)
      refine ⟨ω / tan (d * ω), div_pos hw ht, response (div_pos hw ht) hw, ?_⟩
      rw [delay, phase, div_div_cancel₀ hw.ne', arctan_tan (by linarith [pi_pos]) hi,
        mul_div_cancel_right₀ _ hw.ne']
  refine ⟨range, ?_⟩
  simp only [range]
  constructor
  · exact ⟨week, by linarith⟩
  exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.2], fun h => by linarith [h.2]⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Lag
