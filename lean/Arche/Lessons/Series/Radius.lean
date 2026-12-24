import Mathlib
open Filter Finset Topology Real
namespace Arche.Lessons.Series.Radius
noncomputable section

open scoped ENNReal

def series (c : ℕ → ℂ) (z : ℂ) (n : ℕ) := c n * z^n

def converges (a : ℕ → ℂ) : Prop :=
  ∃ l, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 l)

def radius (c : ℕ → ℂ) : ℝ≥0∞ :=
  sSup {t | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧
    ∃ M : ℝ, ∀ n : ℕ, ‖c n‖ * r^n ≤ M}

private lemma zeroTerm {a : ℕ → ℂ} (ha : converges a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨l,h⟩ := ha
  simpa [sum_range_succ] using ((tendsto_add_atTop_iff_nat 1).2 h).sub h

private lemma absolute {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) : converges a :=
  ⟨_, ha.of_norm.hasSum.tendsto_sum_nat⟩

private lemma inside (c : ℕ → ℂ) (z : ℂ) (hz : ENNReal.ofReal ‖z‖ < radius c) :
    Summable (fun n => ‖series c z n‖) := by
  unfold radius at hz
  simp only [lt_iff_not_ge, sSup_le_iff, not_forall] at hz
  obtain ⟨t, ht, hu⟩ := hz
  obtain ⟨r,hr,rfl,M,hM⟩ := ht
  have ht := lt_of_not_ge hu
  have h : ‖z‖ < r := lt_of_not_ge fun h => ht.not_ge (ENNReal.ofReal_le_ofReal h)
  have hp := lt_of_le_of_lt (norm_nonneg _) h
  have hg := summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr)
    ((div_lt_one hp).mpr h)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hg.mul_left M)
  intro n
  rw [series, norm_mul, norm_pow]
  calc
    _ = ‖c n‖ * r^n * (‖z‖/r)^n := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM n) (by positivity)

private lemma outside (c : ℕ → ℂ) (z : ℂ) (hz : radius c < ENNReal.ofReal ‖z‖) :
    ¬ converges (series c z) := by
  intro h
  obtain ⟨M,hM⟩ := (zeroTerm h).norm.bddAbove_range
  apply hz.not_ge
  apply le_sSup
  refine ⟨‖z‖, norm_nonneg _, rfl, M, fun n => ?_⟩
  simpa [series] using hM (Set.mem_range_self n)

def roots (a : ℕ → ℂ) (n : ℕ) := ‖a n‖ ^ (n:ℝ)⁻¹

private lemma rootTest {a : ℕ → ℂ} {l : ℝ} (h : Tendsto (roots a) atTop (𝓝 l)) :
    (l < 1 → Summable (fun n => ‖a n‖)) ∧ (1 < l → ¬ converges a) := by
  constructor
  · intro hl
    obtain ⟨q,hq,hu⟩ := exists_between hl
    have hp : 0 ≤ l := ge_of_tendsto h (Eventually.of_forall fun i => by unfold roots; positivity)
    apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (hp.trans hq.le) hu)
    simp only [norm_norm, Nat.cofinite_eq_atTop]
    filter_upwards [h.eventually (gt_mem_nhds hq), eventually_gt_atTop 0] with n hn hn'
    simpa [roots, Real.rpow_inv_natCast_pow (norm_nonneg (a n)) hn'.ne'] using
      pow_le_pow_left₀ (by unfold roots; positivity) hn.le n
  · intro hl ha
    obtain ⟨n,hn,hs,hp⟩ := ((h.eventually (lt_mem_nhds hl)).and
      (((zeroTerm ha).norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))).and
        (eventually_gt_atTop 0))).exists
    have large := pow_le_pow_left₀ zero_le_one hn.le n
    rw [one_pow, roots, Real.rpow_inv_natCast_pow (norm_nonneg _) hp.ne'] at large
    exact hs.not_ge large

private lemma betweenRadii {u v : ℝ≥0∞} (h : u < v) :
    ∃ z : ℂ, u < ENNReal.ofReal ‖z‖ ∧ ENNReal.ofReal ‖z‖ < v := by
  obtain ⟨w,hw,hv⟩ := exists_between h
  refine ⟨(w.toReal : ℂ), ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_of_lt (hv.trans_le le_top))]
  exact ⟨hw,hv⟩

private lemma formula (c : ℕ → ℂ) (L : ℝ) (h : Tendsto (roots c) atTop (𝓝 L)) :
    radius c = (ENNReal.ofReal L)⁻¹ := by
  have hz (z : ℂ) : Tendsto (roots (series c z)) atTop (𝓝 (L*‖z‖)) := by
    apply (h.mul_const ‖z‖).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [roots, series, norm_mul, norm_pow, Real.mul_rpow (norm_nonneg (c n)) (pow_nonneg (norm_nonneg z) n),
      Real.pow_rpow_inv_natCast (norm_nonneg z) hn.ne']
  have hp : 0 ≤ L := ge_of_tendsto h (Eventually.of_forall fun i => by unfold roots; positivity)
  rcases hp.eq_or_lt with he|hl
  · subst L
    rw [ENNReal.ofReal_zero, ENNReal.inv_zero]
    by_contra ht
    obtain ⟨z,hz',_⟩ := betweenRadii (lt_top_iff_ne_top.mpr ht)
    exact outside c z hz' (absolute ((rootTest (hz z)).1 (by simp)))
  rw [← ENNReal.ofReal_inv_of_pos hl]
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨z,hu,hv⟩ := betweenRadii hlt
    have hr : L⁻¹ < ‖z‖ := lt_of_not_ge fun he => hu.not_ge (ENNReal.ofReal_le_ofReal he)
    exact (rootTest (hz z)).2 (by rw [inv_lt_iff_one_lt_mul₀ hl] at hr; rwa [mul_comm])
      (absolute (inside c z hv))
  · by_contra! hlt
    obtain ⟨z,hu,hv⟩ := betweenRadii hlt
    have hr := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hl)).mp hv
    exact outside c z hu (absolute ((rootTest (hz z)).1 (by
      rw [← one_div, lt_div_iff₀ hl] at hr; rwa [mul_comm])))

/-- ana.series.radius.proof -/
theorem powerSeries (c : ℕ → ℂ) :
    (∀ z : ℂ, ENNReal.ofReal ‖z‖ < radius c → Summable (fun n => ‖series c z n‖)) ∧
    (∀ z : ℂ, radius c < ENNReal.ofReal ‖z‖ → ¬ converges (series c z)) ∧
    (∀ L : ℝ, Tendsto (roots c) atTop (𝓝 L) → radius c = (ENNReal.ofReal L)⁻¹) :=
  ⟨inside c, outside c, formula c⟩

end
end Arche.Lessons.Series.Radius
