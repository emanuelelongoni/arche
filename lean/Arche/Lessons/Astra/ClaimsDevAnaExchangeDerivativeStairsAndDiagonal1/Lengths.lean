import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Lengths
open Set Real

noncomputable def len (a b : ℝ) :=
  Real.sqrt (a^2+b^2) + Real.sqrt ((1-a)^2+(1-b)^2)

private lemma bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt 2 * (a + b) / 2 ≤ Real.sqrt (a^2+b^2) ∧ Real.sqrt (a^2+b^2) ≤ a + b := by
  constructor
  · apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (a-b)]
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩

theorem lengths : {l : ℝ | ∃ a ∈ Set.Icc (0:ℝ) 1, ∃ b ∈ Set.Icc (0:ℝ) 1, len a b = l} =
    Set.Icc (Real.sqrt 2) 2 := by
  ext l
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨h₁, h₂⟩ := bounds ha.1 hb.1
    obtain ⟨h₃, h₄⟩ := bounds (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    unfold len
    constructor <;> linarith
  · intro hl
    have hc : Continuous (len 0) := by unfold len; fun_prop
    have h : l ∈ Icc (len 0 0) (len 0 1) := by
      norm_num [len, show (1 : ℝ) + 1 = 2 by norm_num]
      exact hl
    obtain ⟨b, hb, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn h
    exact ⟨0, left_mem_Icc.mpr zero_le_one, b, hb, he⟩

end Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Lengths
