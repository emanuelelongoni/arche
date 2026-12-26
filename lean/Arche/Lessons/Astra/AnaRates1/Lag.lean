import Arche.Lessons.Astra.AnaRates1.Memory

namespace Arche.Lessons.Astra.AnaRates1.Lag

open Real Set Filter
open scoped Topology
noncomputable section

def Sol (a ω : ℝ) (x : ℝ → ℝ) :=
  ∀ t, HasDerivAt x (a * (cos (ω * t) - x t)) t

def wave (ω δ t : ℝ) := cos δ * cos (ω * t - δ)

variable {a ω δ : ℝ}

lemma particular (ha : 0 < a) (hd : δ ∈ Ioo 0 (π/2)) (ht : tan δ = ω/a) :
    Sol a ω (wave ω δ) := by
  have hc : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [hd.1, pi_pos], hd.2⟩
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' ha.ne'] at ht
  intro t
  have d := ((((hasDerivAt_id' t).const_mul ω).sub_const δ).cos).const_mul (cos δ)
  refine d.congr_deriv ?_
  have e := cos_add (ω * t - δ) δ
  rw [sub_add_cancel] at e
  rw [wave, e]
  linear_combination sin (ω * t - δ) * ht

lemma memory {x : ℝ → ℝ} (h : Sol a ω x) :
    Memory.Sol univ (fun _ => a) (fun t => a * cos (ω * t)) x := by
  intro t _
  rw [← mul_sub]
  exact (h t).hasDerivWithinAt

lemma general (ha : 0 < a) (hd : δ ∈ Ioo 0 (π/2)) (ht : tan δ = ω/a) (x : ℝ → ℝ) :
    Sol a ω x ↔ ∃ K : ℝ, ∀ t, x t = wave ω δ t + K * exp (-a * t) := by
  have hw := particular ha hd ht
  constructor
  · intro hx
    obtain ⟨K, hK⟩ := Memory.difference convex_univ (mem_univ 0) continuousOn_const
      (memory hx) (memory hw)
    refine ⟨K, fun t => ?_⟩
    have e := hK t (mem_univ t)
    have e' : Memory.A (fun _ => a) 0 t = a * t := by
      simp [Memory.A, intervalIntegral.integral_const, mul_comm]
    rw [e', ← neg_mul] at e
    linarith
  · rintro ⟨K, hK⟩
    rw [funext hK]
    intro t
    refine ((hw t).add ((((hasDerivAt_id' t).const_mul (-a)).exp).const_mul K)).congr_deriv ?_
    ring

theorem certificate (ha : 0 < a) (hw : 0 < ω) (hd : δ ∈ Ioo 0 (π/2))
    (ht : tan δ = ω/a) :
    Sol a ω (wave ω δ) ∧
    (∀ x, Sol a ω x ↔ ∃ K : ℝ, ∀ t, x t = wave ω δ t + K * exp (-a * t)) ∧
    (∀ x, Sol a ω x → Tendsto (fun t => x t - wave ω δ t) atTop (𝓝 0)) ∧
    cos δ ∈ Ioo 0 1 ∧
    (∀ t, wave ω δ t = cos δ * cos (ω * (t - δ/ω))) ∧
    Function.Periodic (fun t => cos (ω * t)) (2*π/ω) ∧
    0 < δ/ω ∧ δ/ω < (2*π/ω)/4 ∧ δ/ω < 1/a := by
  have h := Real.lt_tan hd.1 hd.2
  rw [ht] at h
  refine ⟨particular ha hd ht, general ha hd ht, ?_, ?_, ?_, ?_,
    div_pos hd.1 hw, ?_, ?_⟩
  · intro x hx
    obtain ⟨K, hK⟩ := (general ha hd ht x).mp hx
    simp_rw [hK, add_sub_cancel_left, neg_mul]
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop ha)).const_mul K
  · refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [hd.1, pi_pos], hd.2⟩, ?_⟩
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hd.2.le hd.1
  · intro t
    rw [wave, mul_sub, mul_div_cancel₀ _ hw.ne']
  · intro t
    dsimp only
    rw [mul_add, mul_div_cancel₀ _ hw.ne', cos_add_two_pi]
  · field_simp
    linarith [hd.2]
  · rw [div_lt_div_iff₀ hw ha, one_mul]
    exact (lt_div_iff₀ ha).mp h

end
end Arche.Lessons.Astra.AnaRates1.Lag
