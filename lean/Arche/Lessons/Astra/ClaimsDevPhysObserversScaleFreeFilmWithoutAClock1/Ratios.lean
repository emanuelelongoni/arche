import Arche.Lessons.Astra.ClaimsDevPhysObserversScaleFreeFilmWithoutAClock1.Small
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevPhysObserversScaleFreeFilmWithoutAClock1.Ratios
open Real Filter Set
open scoped Topology
noncomputable section

lemma scaled (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => log (cosh (a*t)) / t) atTop (𝓝 a) := by
  have low : Tendsto (fun t : ℝ => a - log 2 / t) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub (tendsto_const_nhds (x := log 2) |>.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have le : exp (a*t)/2 ≤ cosh (a*t) := by
      rw [cosh_eq]; linarith [exp_pos (-(a*t))]
    have h := log_le_log (by positivity) le
    rw [log_div (by positivity) (by norm_num), log_exp] at h
    rw [le_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne']
    exact h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have le : cosh (a*t) ≤ exp (a*t) := by
      rw [cosh_eq]
      linarith [exp_le_exp.mpr (show -(a*t) ≤ a*t by nlinarith)]
    rw [div_le_iff₀ ht]
    exact (log_le_log (cosh_pos _) le).trans_eq (log_exp _)

lemma large (k n : ℝ) (hk : 0 < k) (hn : 1 < n) :
    Tendsto (fun t : ℝ => log (cosh (n*t/k)) / log (cosh (t/k))) atTop (𝓝 n) := by
  have h := (scaled (n/k) (div_pos (by linarith) hk)).div (scaled (1/k) (by positivity)) (by positivity)
  rw [show n/k / (1/k) = n by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ ht.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]

def ratio (s : ℝ → ℝ) (n t : ℝ) := s (n*t) / s t
def poly (k t : ℝ) := t^2 + k*t

lemma limits (k n : ℝ) (hk : 0 < k) :
    Tendsto (ratio (poly k) n) (𝓝[>] 0) (𝓝 n) ∧ Tendsto (ratio (poly k) n) atTop (𝓝 (n^2)) := by
  constructor
  · have c : ContinuousAt (fun t : ℝ => (n^2*t + k*n)/(t+k)) 0 := by
      fun_prop (disch := positivity)
    have h := c.continuousWithinAt (s := Ioi 0)
    unfold ContinuousWithinAt at h
    simp only [mul_zero, zero_add, mul_div_cancel_left₀ _ hk.ne'] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    unfold ratio poly
    field_simp
  · have z : Tendsto (fun t : ℝ => k/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := ((tendsto_const_nhds (x := n^2)).add (z.mul_const n)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add z) (by norm_num)
    simp only [zero_mul, add_zero, div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply]
    unfold ratio poly
    field_simp

def varies (f : ℝ → ℝ) := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ f s ≠ f t

lemma different {f : ℝ → ℝ} {a b : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a))
    (l : Tendsto f atTop (𝓝 b)) (ne : a ≠ b) : varies f := by
  by_contra e
  unfold varies at e
  push Not at e
  have ha : a = f 1 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using e 1 t zero_lt_one ht))
  have hb : b = f 1 := tendsto_nhds_unique l (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using e 1 t zero_lt_one ht))
  exact ne (ha.trans hb.symm)

def bell (k t : ℝ) := log (cosh (t/k))

lemma power (n : ℝ) (hn : 1 < n) (p t : ℝ) (ht : 0 < t) :
    ratio (fun s => s ^ p) n t = n ^ p := by
  simp only [ratio]
  rw [Real.mul_rpow (by linarith : 0 ≤ n) ht.le, mul_div_cancel_right₀ _ (by positivity)]

theorem certificate (k n : ℝ) (hk : 0 < k) (hn : 1 < n) :
    Tendsto (ratio (poly k) n) (𝓝[>] 0) (𝓝 n) ∧
    Tendsto (ratio (poly k) n) atTop (𝓝 (n^2)) ∧ varies (ratio (poly k) n) ∧
    Tendsto (ratio (bell k) n) (𝓝[>] 0) (𝓝 (n^2)) ∧
    Tendsto (ratio (bell k) n) atTop (𝓝 n) ∧ varies (ratio (bell k) n) ∧
    ∀ p t : ℝ, 0 < t → ratio (fun s => s ^ p) n t = n ^ p := by
  obtain ⟨a,b⟩ := limits k n hk
  have ne : n ≠ n^2 := by nlinarith
  have c : Tendsto (ratio (bell k) n) (𝓝[>] 0) (𝓝 (n^2)) := Small.small k n hk hn
  have d : Tendsto (ratio (bell k) n) atTop (𝓝 n) := large k n hk hn
  exact ⟨a,b,different a b ne,c,d,different c d ne.symm,power n hn⟩

end
end Arche.Lessons.Astra.ClaimsDevPhysObserversScaleFreeFilmWithoutAClock1.Ratios
