import Arche.Lessons.Astra.GeoEight2.Shared

namespace Arche.Lessons.Astra.GeoEight2.Tail
open Shared

/-- After removing the first k terms, dividing the remaining power series
by z^k gives a continuous function even at zero. Use the original series
at a slightly larger radius to dominate the shifted one. -/
lemma tail (f : ℕ → ℂ) (k : ℕ) (h : ∀ z ∈ disk, Summable (fun n => f n * z^n)) :
    ∃ g : ℂ → ℂ, ContinuousOn g disk ∧ ∀ z ∈ disk,
      (∑' n, f n * z^n) = (∑ n ∈ Finset.range k, f n * z^n) + z^k*g z := by
  refine ⟨fun z => ∑' n : ℕ, f (n+k)*z^n,?_,?_⟩
  · intro z hz
    obtain ⟨r,hr,hr'⟩ := exists_between (show ‖z‖ < 1 by simpa [disk] using hz)
    have hp := (norm_nonneg z).trans_lt hr
    have hs := h (r:ℂ) (by simpa [disk,Real.norm_eq_abs,abs_of_pos hp] using hr')
    have major := ((summable_nat_add_iff k).mpr hs.norm).div_const (r^k)
    have cont : ContinuousOn (fun w : ℂ => ∑' n : ℕ, f (n+k)*w^n) (Metric.ball 0 r) := by
      refine continuousOn_tsum (f := fun n w => f (n+k)*w^n) (fun _ => by fun_prop)
        major ?_
      intro n w hw
      have le : ‖w‖ ≤ r := le_of_lt (by simpa using hw)
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,pow_add]
      rw [← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
      gcongr
    exact (cont.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hr))).continuousWithinAt
  intro z hz
  rw [← (h z hz).sum_add_tsum_nat_add k, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_add]
  ring

end Arche.Lessons.Astra.GeoEight2.Tail
