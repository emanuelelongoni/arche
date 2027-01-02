import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Rest
open Real Set

/-- On the time interval the logarithmic distance can decrease no faster than L. -/
theorem bound {f x : ℝ → ℝ} {c r L t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (_hc : f c = 0)
    (hl : 0 < L) (hf : ∀ s, |s-c| ≤ r → |f s| ≤ L*|s-c|)
    (hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (f (x t)) (Icc t₀ t₁) t)
    (hr : ∀ t ∈ Icc t₀ t₁, 0 < |x t-c| ∧ |x t-c| ≤ r) :
    1/L * log (|x t₀-c| / |x t₁-c|) ≤ t₁-t₀ := by
  let g (t : ℝ) := log (x t-c) + L*t
  have d (t) (h : t ∈ Icc t₀ t₁) :
      HasDerivWithinAt g (f (x t)/(x t-c) + L) (Icc t₀ t₁) t := by
    have d1 := ((hd t h).sub_const c).log (abs_pos.mp (hr t h).1)
    have d2 := ((hasDerivAt_id' t).const_mul L).hasDerivWithinAt (s := Icc t₀ t₁)
    rw [mul_one] at d2
    exact d1.add d2
  have m : MonotoneOn g (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => f (x t)/(x t-c) + L)
      (convex_Icc _ _) (fun t h => (d t h).continuousWithinAt)
      (fun t h => (d t (interior_subset h)).mono interior_subset) ?_
    intro t h
    obtain ⟨p,q⟩ := hr t (interior_subset h)
    have e : |f (x t)/(x t-c)| ≤ L := by
      rw [abs_div, div_le_iff₀ p]
      exact hf _ q
    linarith [(abs_le.mp e).1]
  have e := m (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold g at e
  rw [log_div (hr _ (left_mem_Icc.mpr ht)).1.ne' (hr _ (right_mem_Icc.mpr ht)).1.ne',
    log_abs,log_abs,one_div,inv_mul_le_iff₀ hl]
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Rest

