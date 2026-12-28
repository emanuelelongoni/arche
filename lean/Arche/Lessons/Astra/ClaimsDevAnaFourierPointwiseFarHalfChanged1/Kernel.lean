import Arche.Lessons.FourierPointwise.Kernel

open Real Filter Topology
open Arche.Lessons.FourierPointwise.Shared Arche.Lessons.FourierPointwise.Kernel
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Kernel

private lemma primitive {t : ℝ} (ht : 0 < t) (hl : t ≤ 1/4) :
    HasDerivAt (fun x : ℝ => -log (log (1/x))) (1 / (t * log (1/t))) t := by
  have h : log t < 0 := log_neg ht (by linarith)
  simp only [one_div, log_inv]
  have d := (((hasDerivAt_id' t).log ht.ne').neg.log (neg_ne_zero.mpr h.ne)).neg
  convert d using 1
  simp only [Pi.neg_apply]
  field_simp

private lemma integral {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/4) :
    (∫ t in a..(1/4:ℝ), 1 / (t * log (1/t))) = -log (log 4) + log (log (1/a)) := by
  have bounds : ∀ t ∈ Set.uIcc a (1/4), 0 < t ∧ t ≤ 1/4 := by
    rw [Set.uIcc_of_le hb]
    exact fun t ht => ⟨ha.trans_le ht.1, ht.2⟩
  have ci : ContinuousOn (fun t : ℝ => 1 / (t * log (1/t))) (Set.uIcc a (1/4)) := by
    intro t ht
    obtain ⟨p,q⟩ := bounds t ht
    have r : log (1/t) ≠ 0 := (log_pos ((one_lt_div p).mpr (by linarith))).ne'
    have u : 1/t ≠ 0 := by positivity
    have v := mul_ne_zero p.ne' r
    have w := p.ne'
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primitive (bounds t ht).1 (bounds t ht).2) ci.intervalIntegrable]
  norm_num [sub_eq_add_neg]

theorem certificate :
    (∀ (N : ℕ) (t : ℝ), (∀ m : ℤ, t ≠ m) →
      (∑ n ∈ Finset.Icc (-(N:ℤ)) N, wave n t) =
        ((sin ((2*N+1)*π*t) / sin (π*t) : ℝ) : ℂ)) ∧
    Tendsto (fun a : ℝ => ∫ t in a..(1/4:ℝ), 1 / (t * log (1/t))) (𝓝[>] 0) atTop := by
  constructor
  · intro N t ht
    have nz : sin (π*t) ≠ 0 := by
      intro h
      obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp h
      apply ht m
      apply mul_left_cancel₀ pi_ne_zero
      rw [← hm, mul_comm]
    rw [← D_waves, ← (eq_div_iff nz).mpr (D_sin N t)]
  have lim : Tendsto (fun a : ℝ => log (log (1/a))) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  refine (tendsto_atTop_add_const_left _ (-log (log 4)) lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with a ha hb
  exact (integral ha (le_of_lt hb)).symm

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Kernel
