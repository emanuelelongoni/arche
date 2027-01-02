import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevPhysObserversScaleFreeFilmWithoutAClock1.Small

open Real Filter Topology
noncomputable section

private def f (a t : ℝ) := log (cosh (a*t))
private def slope (a t : ℝ) := sinh (a*t) * a / cosh (a*t)
private def second (a t : ℝ) := a^2 / cosh (a*t)^2

private lemma firstStep (a t : ℝ) : HasDerivAt (f a) (slope a t) t := by
  have d : HasDerivAt (fun s => a*s) a t := by simpa using (hasDerivAt_id' t).const_mul a
  exact d.cosh.log (cosh_pos _).ne'

private lemma secondStep (a t : ℝ) : HasDerivAt (slope a) (second a t) t := by
  have d : HasDerivAt (fun s => a*s) a t := by simpa using (hasDerivAt_id' t).const_mul a
  refine ((d.sinh.mul_const a).fun_div d.cosh (cosh_pos _).ne').congr_deriv ?_
  unfold second
  congr 1
  linear_combination a^2 * cosh_sq_sub_sinh_sq (a*t)

/-- Each log cosh and its first derivative vanish at zero. The second derivatives
have nonzero limits for both positive scale factors. -/
private lemma limit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => f a t / f b t) (𝓝[>] 0) (𝓝 (a^2 / b^2)) := by
  have start (u : ℝ) : Tendsto (f u) (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (firstStep u 0).continuousAt.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have flat (u : ℝ) : Tendsto (slope u) (𝓝[>] 0) (𝓝 0) := by
    simpa [slope] using (secondStep u 0).continuousAt.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have accel (u : ℝ) (hu : 0 < u) : Tendsto (second u) (𝓝[>] 0) (𝓝 (u^2)) ∧ 0 < u^2 := by
    have hc : Continuous (second u) := by
      unfold second
      exact continuous_const.div ((Real.continuous_cosh.comp (continuous_const_mul u)).pow 2) fun _ => (sq_pos_of_pos (cosh_pos _)).ne'
    exact ⟨by simpa [second] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)),
      by positivity⟩
  have ds : ∀ᶠ t in 𝓝[>] (0:ℝ), slope b t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_pos (mul_pos (sinh_pos_iff.mpr (mul_pos hb ht)) hb) (cosh_pos _)).ne'
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall (firstStep a))
    (Eventually.of_forall (firstStep b)) ds (start a) (start b) ?_
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall (secondStep a))
    (Eventually.of_forall (secondStep b)) (Eventually.of_forall fun t => ?_) (flat a) (flat b)
    ((accel a ha).1.div (accel b hb).1 (accel b hb).2.ne')
  exact (div_pos (sq_pos_of_pos hb) (sq_pos_of_pos (cosh_pos _))).ne'

theorem small (k n : ℝ) (hk : 0 < k) (hn : 1 < n) :
    Tendsto (fun t : ℝ => log (cosh (n*t/k)) / log (cosh (t/k))) (𝓝[>] 0) (𝓝 (n^2)) := by
  have h := limit (n/k) (1/k) (div_pos (by linarith) hk) (by positivity)
  rw [show (n/k)^2 / (1/k)^2 = n^2 by field_simp] at h
  simpa only [f, div_mul_eq_mul_div, one_mul] using h

end
end Arche.Lessons.Astra.ClaimsDevPhysObserversScaleFreeFilmWithoutAClock1.Small
