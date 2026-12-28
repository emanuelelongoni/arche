import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Race

open Real Filter
open scoped Topology
noncomputable section

/-- Time in units of τ for a height in units of ℓ. -/
def time (x : ℝ) := arcosh (exp x)

lemma time_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ time x :=
  arcosh_nonneg (Real.one_le_exp_iff.mpr hx)

lemma solves {x : ℝ} (hx : 0 ≤ x) : cosh (time x) = exp x :=
  cosh_arcosh (Real.one_le_exp_iff.mpr hx)

lemma unique {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (t : ℝ) :
    (0 ≤ t ∧ log (cosh (t / τ)) = x) ↔ t = τ * time x := by
  constructor
  · rintro ⟨ht, he⟩
    rw [← he, time, exp_log (cosh_pos _), arcosh_cosh (div_nonneg ht hτ.le),
      mul_div_cancel₀ _ hτ.ne']
  · rintro rfl
    rw [mul_div_cancel_left₀ _ hτ.ne', solves hx, log_exp]
    exact ⟨mul_nonneg hτ.le (time_nonneg hx), rfl⟩

/-- The extra time over terminal-speed travel tends to log 2. -/
lemma offset : Tendsto (fun x => time x - x) atTop (𝓝 (log 2)) := by
  have large : Tendsto time atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change x ≤ time x
    rw [← Real.exp_le_exp, time, exp_arcosh (Real.one_le_exp_iff.mpr hx)]
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  have tail : Tendsto (fun x => exp (-(time x))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp large)
  have lim := (tendsto_const_nhds (x := (2 : ℝ))).div
    (tendsto_const_nhds (x := (1 : ℝ)) |>.add (tail.pow 2)) (by norm_num)
  have loglim := lim.log (by norm_num)
  norm_num only [zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at loglim
  refine loglim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Pi.div_apply]
  apply Real.exp_injective
  rw [exp_log (by positivity), exp_sub, ← solves hx, cosh_eq, exp_neg]
  have p := exp_pos (time x)
  field_simp

lemma earlier {x : ℝ} (hx : 0 < x) : time (2 * x) < 2 * time x := by
  have ht : 0 < time x := arcosh_pos (Real.one_lt_exp_iff.mpr hx)
  apply (cosh_strictMonoOn.lt_iff_lt (time_nonneg (by positivity : 0 ≤ 2*x))
    (show 0 ≤ 2 * time x by positivity)).mp
  rw [cosh_two_mul, solves hx.le, solves (by positivity : 0 ≤ 2*x), two_mul, exp_add, ← sq]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (sinh_pos_iff.mpr ht))

theorem certificate {ℓ g : ℝ} (hl : 0 < ℓ) (hg : 0 < g) :
    let τ := Real.sqrt (ℓ / g)
    ∃ t₁ t₄ : ℝ → ℝ,
      (∀ h : ℝ, 0 < h →
        (∀ t, (0 ≤ t ∧ ℓ * log (cosh (t / τ)) = h) ↔ t = t₁ h) ∧
        (∀ t, (0 ≤ t ∧ 4 * ℓ * log (cosh (t / (2 * τ))) = 2 * h) ↔ t = t₄ h) ∧
        t₁ h < t₄ h) ∧
      Tendsto (fun h => t₄ h - t₁ h) atTop (𝓝 (τ * log 2)) := by
  intro τ
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨fun h => τ * time (h/ℓ), fun h => 2 * τ * time (h/(2*ℓ)), ?_, ?_⟩
  · intro h hh
    refine ⟨fun t => ?_, fun t => ?_, ?_⟩
    · rw [← unique (by positivity : 0 ≤ h/ℓ) ht, eq_div_iff hl.ne', mul_comm ℓ]
    · rw [← unique (by positivity : 0 ≤ h/(2*ℓ)) (by positivity : 0 < 2*τ),
        eq_div_iff (by positivity : 2*ℓ ≠ 0)]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩
    · have hlt := earlier (by positivity : 0 < h / (2 * ℓ))
      rw [show 2 * (h / (2 * ℓ)) = h / ℓ by ring] at hlt
      linarith [mul_lt_mul_of_pos_left hlt ht]
  · have one := offset.comp (tendsto_id.atTop_div_const hl)
    have four := offset.comp (tendsto_id.atTop_div_const (by positivity : 0 < 2 * ℓ))
    have gap := (four.const_mul (2 * τ)).sub (one.const_mul τ)
    rw [show 2 * τ * log 2 - τ * log 2 = τ * log 2 by ring] at gap
    refine gap.congr' (.of_forall fun h => ?_)
    simp only [Function.comp_apply, id_eq]
    ring

end
end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Race
