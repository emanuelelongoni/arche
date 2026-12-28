import Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Limits

open Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Shared
open Set MeasureTheory Filter Topology

lemma area (a b : ℝ) (n : ℕ) : (∫ x, fixed a b n x) = ((n:ℝ)+1)^(a+b) := by
  rw [fixed, integral_indicator_const _ measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (by positivity), smul_eq_mul, sub_zero, mul_comm,
    Real.rpow_add (by positivity)]

lemma moving_area (a b : ℝ) (n : ℕ) : (∫ x, moving a b n x) = ((n:ℝ)+1)^(a+b) := by
  rw [moving, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (le_add_of_nonneg_right (by positivity)), smul_eq_mul,
    add_sub_cancel_left, mul_comm, Real.rpow_add (by positivity)]

private lemma base : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

private lemma decay {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)^a) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp base

private lemma growth {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp base

lemma zero (a b : ℝ) (h : b < 0 ∨ a < 0) (x : ℝ) :
    Tendsto (fun n => fixed a b n x) atTop (𝓝 0) := by
  rcases h with hb | ha
  · apply tendsto_const_nhds.congr'
    by_cases hx : 0 < x
    · filter_upwards [(decay hb).eventually (gt_mem_nhds hx)] with n hn
      exact (indicator_of_notMem (show x ∉ Ioo 0 (((n : ℝ)+1)^b) from
        fun h => hn.not_ge h.2.le) _).symm
    · exact Eventually.of_forall fun n =>
        (indicator_of_notMem (show x ∉ Ioo 0 (((n : ℝ)+1)^b) from fun h => hx h.1) _).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (decay ha) ?_ ?_
    · intro n
      simp only [fixed, indicator]
      split <;> positivity
    · intro n
      simp only [fixed, indicator]
      split <;> first | exact le_rfl | positivity

def Claims (a b : ℝ) : Prop :=
  (∀ n : ℕ, (∫ x, fixed a b n x) = ((n:ℝ)+1)^(a+b)) ∧
  (∀ n : ℕ, (∫ x, moving a b n x) = ((n:ℝ)+1)^(a+b)) ∧
  (b < 0 ∨ a < 0 → ∀ x, Tendsto (fun n => fixed a b n x) atTop (𝓝 0)) ∧
  (b = 0 → a = 0 → ∀ n, fixed a b n = fixed a b 0 ∧ (∫ x, fixed a b n x) = 1) ∧
  (b = 0 → 0 < a → ∀ x ∈ Ioo (0:ℝ) 1, Tendsto (fun n => fixed a b n x) atTop atTop) ∧
  (0 < b → a = 0 → ∀ x : ℝ, 0 < x → ∀ᶠ n in atTop, fixed a b n x = 1) ∧
  (0 < b → 0 < a → ∀ x : ℝ, 0 < x → Tendsto (fun n => fixed a b n x) atTop atTop) ∧
  (∀ x, Tendsto (fun n => moving a b n x) atTop (𝓝 0))

theorem limits (a b : ℝ) : Claims a b := by
  refine ⟨area a b, moving_area a b, zero a b, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl rfl n
    rw [area]
    simp [fixed]
  · rintro rfl ha x hx
    apply (growth ha).congr'
    exact Eventually.of_forall fun n => by simp [fixed, hx]
  · rintro hb rfl x hx
    filter_upwards [(growth hb).eventually (eventually_gt_atTop x)] with n hn
    rw [fixed, indicator_of_mem (show x ∈ Ioo 0 (((n:ℝ)+1)^b) from ⟨hx, hn⟩), Real.rpow_zero]
  · intro hb ha x hx
    apply (growth ha).congr'
    filter_upwards [(growth hb).eventually (eventually_gt_atTop x)] with n hn
    rw [fixed, indicator_of_mem (show x ∈ Ioo 0 (((n:ℝ)+1)^b) from ⟨hx, hn⟩)]
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [base.eventually (eventually_gt_atTop x)] with n hn
    rw [moving, indicator_of_notMem (show x ∉ Ico ((n:ℝ)+1) ((n:ℝ)+1+((n:ℝ)+1)^b) from
      fun h => hn.not_ge h.1)]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Limits
