import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Values

open Metric Filter
open scoped Topology

def Possible (w : ℕ → ℂ) : Prop :=
  ∃ (r : ℝ) (_ : 0 < r) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 r) ∧
    ∀ᶠ n : ℕ in atTop, f (1 / (n : ℂ)) = w n

/-- Agreement along any subsequence going to infinity identifies the germ. -/
lemma matching {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (he : ∀ᶠ n in atTop, f (1 / (k n : ℂ)) = g (1 / (k n : ℂ))) :
    f =ᶠ[𝓝 0] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  intro avoid
  obtain ⟨n, yes, no⟩ := (he.and ((ht.comp hk).eventually avoid)).exists
  exact no yes

lemma alternating : ¬ Possible (fun n => (-1 : ℂ)^n / n) := by
  rintro ⟨r, hr, f, df, h⟩
  have hf := df.analyticOnNhd isOpen_ball _ (mem_ball_self hr)
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    exact tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have pos : f =ᶠ[𝓝 0] id := by
    apply matching hf analyticAt_id even
    filter_upwards [even.eventually h] with n hn
    simpa [pow_mul] using hn
  have neg : f =ᶠ[𝓝 0] -id := by
    apply matching hf analyticAt_id.neg odd
    filter_upwards [odd.eventually h] with n hn
    simpa [pow_succ, pow_mul, neg_div] using hn
  have e := (pos.symm.trans neg).deriv_eq
  norm_num [deriv.neg] at e

lemma root : ¬ Possible (fun n => 1 / (Real.sqrt (n : ℝ) : ℂ)) := by
  rintro ⟨r, hr, f, df, h⟩
  have hf := df.analyticOnNhd isOpen_ball _ (mem_ball_self hr)
  have e : f ^ 2 =ᶠ[𝓝 0] id := by
    apply matching (hf.pow 2) analyticAt_id tendsto_id
    filter_upwards [h] with n hn
    change f (1 / (n : ℂ)) ^ 2 = 1 / (n : ℂ)
    rw [hn, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), one_pow, Complex.ofReal_natCast]
  have order : analyticOrderNatAt (f ^ 2) 0 = 1 := by
    simp [analyticOrderNatAt, analyticOrderAt_congr e]
  rw [analyticOrderNatAt_pow hf, smul_eq_mul] at order
  omega

theorem certificate :
    Possible (fun n => 1 / (n : ℂ)^2) ∧
    ¬ Possible (fun n => (-1 : ℂ)^n / n) ∧
    Possible (fun n => (n : ℂ) / (n + 1 : ℂ)) ∧
    ¬ Possible (fun n => 1 / (Real.sqrt (n : ℝ) : ℂ)) := by
  refine ⟨⟨1, one_pos, fun z => z^2, by fun_prop, .of_forall fun n => by simp⟩,
    alternating, ⟨1, one_pos, fun z => 1/(1+z), ?_, ?_⟩, root⟩
  · intro z hz
    have ne : 1 + z ≠ 0 := by
      intro e
      have eq : z = -1 := by linear_combination e
      simp [eq] at hz
    exact ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.const_add 1) ne).differentiableWithinAt
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show 1 + 1 / (n : ℂ) = (n + 1 : ℂ) / n by field_simp, one_div, inv_div]

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Values
