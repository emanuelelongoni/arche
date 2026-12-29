import Mathlib

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Dini

def good (f : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t => |f t + f (-t)| / t) (Ioc 0 (1/2 : ℝ))

/-- A continuous continuation only matters near zero. -/
private lemma test {f g : ℝ → ℝ} (hf : Continuous f) (hg : f =ᶠ[𝓝 0] g) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      (good f ↔ IntegrableOn (fun t => |g t + g (-t)| / t) (Ioo 0 d)) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hg
  let d := min r (1/2 : ℝ)
  have hd : 0 < d := lt_min hr (by norm_num)
  have hle : d ≤ 1/2 := min_le_right _ _
  refine ⟨d, hd, by linarith, ?_⟩
  let F := fun t => |f t + f (-t)| / t
  have away : IntegrableOn F (Icc d (1/2)) :=
    ContinuousOn.integrableOn_Icc (ContinuousOn.div
      ((hf.add (hf.comp continuous_id.neg)).abs.continuousOn) continuousOn_id (fun t ht => (hd.trans_le ht.1).ne'))
  have near : IntegrableOn F (Ioo 0 d) ↔
      IntegrableOn (fun t => |g t + g (-t)| / t) (Ioo 0 d) := by
    refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioo
    have htr := ht.2.trans_le (min_le_left _ _)
    have hp := h (y := t) (by simpa [Real.dist_eq, abs_of_pos ht.1] using htr)
    have hn := h (y := -t) (by simpa [Real.dist_eq, abs_of_pos ht.1] using htr)
    simp only [F, hp, hn]
  rw [← near]
  constructor
  · intro hgood
    exact hgood.mono_set fun t ht => ⟨ht.1, ht.2.le.trans hle⟩
  · intro hi
    apply (integrableOn_union.mpr ⟨hi, away⟩).mono_set
    intro t ht
    exact (lt_or_ge t d).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)

/-- Substitution u = -log t sends the near-zero question to a power integral at infinity. -/
private lemma changeLog {d : ℝ} (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t⁻¹ * ((-log t)^n)⁻¹) (Ioo 0 d) ↔ 1 < n := by
  let u := fun t : ℝ => -log t
  have hu : AntitoneOn u (Ioo 0 d) := fun _ ha _ _ hab => neg_le_neg (log_le_log ha.1 hab)
  have image : u '' Ioo 0 d = Ioi (-log d) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact neg_lt_neg (log_lt_log ht.1 ht.2)
    · intro hy
      refine ⟨exp (-y), ⟨exp_pos _, ?_⟩, by simp [u]⟩
      exact (Real.lt_log_iff_exp_lt hd).mp (by change -log d < y at hy; linarith)
  have hm := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    (f := u) (f' := fun t : ℝ => -t⁻¹) measurableSet_Ioo
    (fun t ht => (Real.hasDerivAt_log ht.1.ne').neg.hasDerivWithinAt) hu
    (fun t => (t ^ n)⁻¹)
  rw [image] at hm
  simp only [neg_neg, smul_eq_mul, u] at hm
  rw [← hm]
  have hp := neg_pos.mpr (Real.log_neg hd hd')
  have hi := integrableOn_Ioi_rpow_iff (s := -(n : ℝ)) hp
  have he : EqOn (fun t : ℝ => t ^ (-(n : ℝ))) (fun t => (t ^ n)⁻¹) (Ioi (-log d)) := by
    intro t ht
    simp only [Real.rpow_neg (hp.trans ht).le, Real.rpow_natCast]
  rw [integrableOn_congr_fun he measurableSet_Ioi, neg_lt_neg_iff] at hi
  exact_mod_cast hi

def logExample (n : ℕ) (t : ℝ) := 1 / log (1/|t|)^n

private lemma logarithmic {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ)
    (hg : f =ᶠ[𝓝 0] logExample n) : good f ↔ 1 < n := by
  obtain ⟨d, hd, hd', h⟩ := test hf hg
  rw [h, ← changeLog hd hd' n]
  have he : EqOn (fun t => |logExample n t + logExample n (-t)| / t)
      (fun t => 2 * (t⁻¹ * ((-log t)^n)⁻¹)) (Ioo 0 d) := by
    intro t ht
    have hp := neg_pos.mpr (Real.log_neg ht.1 (ht.2.trans hd'))
    simp only [logExample, abs_neg, abs_of_pos ht.1, one_div, Real.log_inv]
    rw [abs_of_pos (by positivity)]
    ring
  rw [integrableOn_congr_fun he measurableSet_Ioo]
  exact integrable_const_mul_iff (by norm_num : IsUnit (2 : ℝ)) _

theorem which_satisfy_dini (f : ℝ → ℝ) (hf : Continuous f) :
    (f =ᶠ[𝓝 0] (fun t => |t| ^ (1/3 : ℝ)) → good f) ∧
    (f =ᶠ[𝓝 0] logExample 1 → ¬ good f) ∧
    (f =ᶠ[𝓝 0] logExample 2 → good f) ∧
    (f =ᶠ[𝓝 0] (fun t => if 0 < t then 1/log (1/t) else -(1/log (1/(-t)))) → good f) := by
  refine ⟨?_, fun h => by simp [logarithmic hf 1 h], fun h => by norm_num [logarithmic hf 2 h], ?_⟩
  · intro hg
    obtain ⟨d, hd, _, h⟩ := test hf hg
    rw [h]
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1/3-1) hd).mpr (by norm_num)
    refine IntegrableOn.congr_fun (hi.const_mul (2 : ℝ)) (fun t ht => ?_) measurableSet_Ioo
    have hp := ht.1
    simp only [abs_neg, abs_of_pos hp, Real.rpow_sub_one hp.ne']
    rw [abs_of_pos (by positivity)]
    ring
  · intro hg
    obtain ⟨d, _, _, h⟩ := test hf hg
    rw [h]
    refine (integrableOn_zero (μ := volume) (s := Ioo 0 d) (ε' := ℝ)).congr_fun
      (fun t ht => ?_) measurableSet_Ioo
    simp [ht.1, not_lt.mpr (neg_nonpos.mpr ht.1.le)]

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Dini
