import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober1.Phase

open Real

theorem angle (a ω : ℝ) (ha : 0 < a) (hw : 0 < ω) :
    ∃! δ : ℝ, (0 < δ ∧ δ < π / 2) ∧ tan δ = ω/a := by
  refine ⟨arctan (ω/a), ⟨⟨arctan_pos.mpr (by positivity), arctan_lt_pi_div_two _⟩,
    tan_arctan _⟩, ?_⟩
  rintro δ ⟨⟨h1,h2⟩,he⟩
  rw [← he, arctan_tan (by linarith) h2]

theorem m3 (a ω δ : ℝ) (ha : 0 < a) (hw : 0 < ω) (hd : 0 < δ) (hu : δ < π/2)
    (ht : tan δ = ω/a) :
    cos δ = a / √(a^2 + ω^2) ∧
    (∀ t : ℝ, HasDerivAt (fun s => cos δ * cos (ω*s - δ))
      (a * (cos (ω*t) - cos δ * cos (ω*t - δ))) t) ∧
    δ / ω < π / (2 * ω) ∧ δ / ω < 1/a := by
  have hc : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith,hu⟩
  have h : sin δ * a = ω * cos δ := (div_eq_div_iff hc.ne' ha.ne').mp
    ((tan_eq_sin_div_cos δ).symm.trans ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : 0 < a^2 + ω^2 := by positivity
    rw [eq_div_iff (sqrt_pos.mpr hs).ne']
    have hsq : (cos δ * √(a^2 + ω^2))^2 = a^2 := by
      rw [mul_pow, sq_sqrt hs.le]
      linear_combination a^2 * sin_sq_add_cos_sq δ - (sin δ*a + ω*cos δ) * h
    exact (sq_eq_sq₀ (by positivity) ha.le).mp hsq
  · intro t
    convert ((((hasDerivAt_id' t).const_mul ω).sub_const δ).cos.const_mul (cos δ)) using 1
    have he := cos_add (ω*t - δ) δ
    rw [sub_add_cancel] at he
    rw [he]
    linear_combination -sin (ω*t - δ) * h
  · rw [← div_div]; exact div_lt_div_of_pos_right hu hw
  · have hlt := lt_tan hd hu
    rw [ht, lt_div_iff₀ ha] at hlt
    rw [div_lt_div_iff₀ hw ha, one_mul]
    exact hlt

theorem m6 (δ : ℝ) (hd : 0 < δ) (hu : δ < π/2) (ht : tan δ = 2*π/0.0046) :
    1/1370 < cos δ ∧ cos δ < 1/1360 ∧ 12 * cos δ < 1/100 := by
  rw [(m3 0.0046 (2*π) δ (by norm_num) (by positivity) hd hu ht).1]
  have hs : 0 < √(0.0046^2 + (2*π)^2) := by positivity
  have lower : 1/1370 < 0.0046 / √(0.0046^2 + (2*π)^2) := by
    rw [div_lt_div_iff₀ (by norm_num) hs, one_mul, sqrt_lt' (by norm_num)]
    nlinarith [pi_lt_d4,pi_pos]
  have upper : 0.0046 / √(0.0046^2 + (2*π)^2) < 1/1360 := by
    rw [div_lt_div_iff₀ hs (by norm_num), one_mul, lt_sqrt (by norm_num)]
    nlinarith [pi_gt_d4]
  exact ⟨lower, upper, by linarith⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober1.Phase
