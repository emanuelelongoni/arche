import Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Limits

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Fixed
open Shared MeasureTheory Set Real Filter Topology
open scoped ENNReal

private lemma byBound {a b : ℝ} {g : ℝ → ℝ} (hg : Integrable g)
    (le : ∀ t : ℝ, 1 ≤ t → ∀ x : ℝ, 0 < x → x < t^b → t^a ≤ g x) :
    (∫⁻ x, roof (fixed a b) x) < ∞ := by
  apply lt_of_le_of_lt _ hg.lintegral_lt_top
  apply lintegral_mono
  intro x
  apply iSup_le
  intro n
  by_cases hx : x ∈ Ioo (0 : ℝ) (((n:ℝ)+1)^b)
  · rw [fixed, indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (le _ (by simp) _ hx.1 hx.2)
  · simp [fixed, hx]

lemma upper (a b : ℝ) (h : a ≤ 0 ∧ b ≤ 0 ∨ a+b < 0) :
    (∫⁻ x, roof (fixed a b) x) < ∞ := by
  let unit := (Ioc (0:ℝ) 1).indicator fun _ => (1:ℝ)
  have hu : Integrable unit := (integrableOn_const).integrable_indicator measurableSet_Ioc
  by_cases h0 : a ≤ 0 ∧ b ≤ 0
  · apply byBound hu
    intro t ht x hx hx'
    unfold unit
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from
      ⟨hx, hx'.le.trans (rpow_le_one_of_one_le_of_nonpos ht h0.2)⟩)]
    exact rpow_le_one_of_one_le_of_nonpos ht h0.1
  have small := h.resolve_left h0
  have bound (hb : b ≠ 0) (hr : a/b ≤ 0) (t : ℝ) (ht : 1 ≤ t) (x : ℝ)
      (hx : 0 < x) (hx' : x < t^b) : t^a ≤ x^(a/b) := by
    have hh := rpow_le_rpow_of_nonpos hx hx'.le hr
    rwa [← rpow_mul (by linarith : 0 ≤ t), mul_div_cancel₀ _ hb] at hh
  by_cases hb : 0 < b
  · have hr : a/b < -1 := (div_lt_iff₀ hb).mpr (by linarith)
    have hi := (integrableOn_Ioi_rpow_of_lt hr zero_lt_one).integrable_indicator measurableSet_Ioi
    apply byBound (hu.add hi)
    intro t ht x hx hx'
    rw [Pi.add_apply]
    unfold unit
    by_cases h1 : x ≤ 1
    · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx,h1⟩),
        indicator_of_notMem (show x ∉ Ioi (1:ℝ) from not_lt.mpr h1), add_zero]
      exact rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    · rw [indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun e => h1 e.2),
        indicator_of_mem (show x ∈ Ioi (1:ℝ) from lt_of_not_ge h1), zero_add]
      exact bound hb.ne' (by linarith) t ht x hx hx'
  · have ha : 0 < a := lt_of_not_ge fun e => h0 ⟨e,le_of_not_gt hb⟩
    have neg : b < 0 := by linarith
    have hr : -1 < a/b := (lt_div_iff_of_neg neg).mpr (by linarith)
    have hi := ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr).integrable_indicator
      measurableSet_Ioo
    apply byBound hi
    intro t ht x hx hx'
    rw [indicator_of_mem (show x ∈ Ioo (0:ℝ) 1 from
      ⟨hx, hx'.trans_le (rpow_le_one_of_one_le_of_nonpos ht neg.le)⟩)]
    exact bound neg.ne (div_nonpos_of_nonneg_of_nonpos ha.le neg.le) t ht x hx hx'


/-- A dominated sequence of area one cannot tend to zero everywhere. -/
private lemma obstruction (a b u : ℝ) (hu : u ≠ 0) (ha : u ≤ a) (hb : -u ≤ b)
    (fin : (∫⁻ x, roof (fixed a b) x) < ∞) : False := by
  let F := fun n x => ENNReal.ofReal (fixed u (-u) n x)
  have meas (n : ℕ) : Measurable (F n) :=
    (measurable_const.indicator measurableSet_Ioo).ennreal_ofReal
  have dom (n : ℕ) : F n ≤ᵐ[volume] roof (fixed a b) := by
    filter_upwards with x
    apply le_iSup_of_le n
    have ht : 1 ≤ (n:ℝ) + 1 := by simp
    by_cases hx : x ∈ Ioo (0:ℝ) (((n:ℝ)+1)^(-u))
    · have hx' : x ∈ Ioo (0:ℝ) (((n:ℝ)+1)^b) :=
        ⟨hx.1,hx.2.trans_le (rpow_le_rpow_of_exponent_le ht hb)⟩
      simp only [F, fixed, indicator_of_mem hx, indicator_of_mem hx']
      exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le ht ha)
    · simp [F, fixed, hx]
  have lim (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    have cond : -u < 0 ∨ u < 0 := by rcases hu.lt_or_gt with e|e <;> [right; left] <;> linarith
    simpa only [F, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (Limits.zero u (-u) cond x)
  have mass (n : ℕ) : (∫⁻ x, F n x) = 1 := by
    have hi : Integrable (fixed u (-u) n) :=
      (integrableOn_const).integrable_indicator measurableSet_Ioo
    have nn : 0 ≤ᵐ[volume] fixed u (-u) n := by
      filter_upwards with x
      exact indicator_nonneg (fun _ _ => by positivity) x
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hi nn, Limits.area]
    simp
  have bad := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
    _ meas dom fin.ne (Eventually.of_forall lim)
  simp only [mass, lintegral_zero] at bad
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds bad)

theorem finite (a b : ℝ) :
    (∫⁻ x, roof (fixed a b) x) < ∞ ↔ a ≤ 0 ∧ b ≤ 0 ∨ a+b < 0 := by
  refine ⟨fun fin => ?_, upper a b⟩
  by_contra! h
  by_cases ha : a = 0
  · exact obstruction a b (-b) (by have := h.1 ha.le; linarith) (by linarith [h.2])
      (by simp) fin
  · exact obstruction a b a ha le_rfl (by linarith [h.2]) fin

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Fixed
