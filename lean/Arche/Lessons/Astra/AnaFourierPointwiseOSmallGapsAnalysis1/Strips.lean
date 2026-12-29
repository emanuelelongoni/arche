import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Shared
import Arche.Lessons.FourierPointwise.Kernel

/-! Steps 1 and 2. Compare each right endpoint rectangle with the integral on its own interval and its neighbour. The last rectangle has zero height. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Strips

open Set Metric Filter Topology
open scoped unitInterval
open Real Function _root_.MeasureTheory Shared Arche.Lessons.FourierPointwise.Kernel
open scoped Classical
set_option maxHeartbeats 650000


lemma numerator : StrictAntiOn (fun x : ℝ => x*cos x - sin x) (Icc 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (by fun_prop)
  rw [interior_Icc]
  intro x hx
  have der := ((hasDerivAt_id' x).mul (hasDerivAt_cos x)).sub (hasDerivAt_sin x)
  change deriv ((fun x : ℝ => x) * cos - sin) x < 0
  rw [der.deriv]
  nlinarith [mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]

theorem falling : StrictAntiOn sinc (Icc 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) continuous_sinc.continuousOn
  rw [interior_Icc]
  intro x hx
  have eq : sinc =ᶠ[𝓝 x] fun t => sin t/t := by
    filter_upwards [lt_mem_nhds hx.1] with t ht using sinc_of_ne_zero (show 0 < t from ht).ne'
  rw [eq.deriv_eq]
  change deriv (sin / (fun x : ℝ => x)) x < 0
  rw [((hasDerivAt_sin x).div (hasDerivAt_id' x) hx.1.ne').deriv]
  have lt := numerator (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hx) hx.1
  simp only [zero_mul,sin_zero,sub_zero] at lt
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx.1)

def cut (n k : ℕ) := k * mesh n

lemma start (n) : cut n 0 = 0 := by simp [cut]
lemma stop (n) : cut n (n+1) = π := by simpa [cut] using last n
lemma gap (n k) : cut n (k+1) - cut n k = mesh n := by unfold cut; push_cast; ring

lemma node (n k : ℕ) (h : k ≤ n+1) : cut n k ∈ Icc 0 π := by
  refine ⟨mul_nonneg (by positivity) (mesh_pos n).le,?_⟩
  rw [← stop n]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mesh_pos n).le

lemma bound (n k : ℕ) (h : k < n+1) :
    mesh n * sinc (cut n (k+1)) < (∫ x in cut n k..cut n (k+1), sinc x) ∧
    (∫ x in cut n k..cut n (k+1), sinc x) ≤ mesh n * sinc (cut n k) := by
  have l := node n k h.le
  have r := node n (k+1) h
  have lt := sub_pos.mp (show 0 < cut n (k+1) - cut n k by rw [gap]; exact mesh_pos n)
  have sub := Icc_subset_Icc l.1 r.2
  have a := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => sinc (cut n (k+1))) lt continuousOn_const continuous_sinc.continuousOn
    (fun _ hx => falling.antitoneOn (sub (Ioc_subset_Icc_self hx)) r hx.2)
    ⟨_,left_mem_Icc.mpr lt.le,falling l r lt⟩
  have b := intervalIntegral.integral_mono_on (g := fun _ => sinc (cut n k)) lt.le
    (continuous_sinc.intervalIntegrable _ _ (μ := volume)) intervalIntegrable_const
    (fun _ hx => falling.antitoneOn l (sub hx) hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,gap] at a b
  exact ⟨a,b⟩

lemma rectangles (n : ℕ) :
    sines n (peak n) = ∑ k ∈ Finset.range n, mesh n * sinc (cut n (k+1)) := by
  unfold sines
  apply Finset.sum_congr rfl
  intro k _
  have g : 0 < cut n (k+1) := mul_pos (by positivity) (mesh_pos n)
  have e : 2 * π * (k+1) * peak n = cut n (k+1) := by
    unfold peak cut mesh
    push_cast
    field_simp
  rw [e,sinc_of_ne_zero g.ne']
  generalize sin (cut n (k+1)) = u
  unfold cut
  push_cast
  have m := mesh_pos n
  field_simp

lemma ends (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), mesh n * sinc (cut n (k+1))) = sines n (peak n) ∧
    (∑ k ∈ Finset.range (n+1), mesh n * sinc (cut n k)) = mesh n + sines n (peak n) := by
  constructor
  · rw [rectangles,Finset.sum_range_succ,stop,sinc_of_ne_zero pi_pos.ne',sin_pi]
    simp
  · rw [rectangles,Finset.sum_range_succ',start,sinc_zero,mul_one,add_comm]

theorem squeeze (n : ℕ) : S - mesh n ≤ sines n (peak n) ∧ sines n (peak n) < S := by
  have e := intervalIntegral.sum_integral_adjacent_intervals (f := sinc) (a := cut n)
    (n := n+1) (μ := volume) (fun _ _ => continuous_sinc.intervalIntegrable _ _)
  rw [start,stop] at e
  have a := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (fun k hk => (bound n k (Finset.mem_range.mp hk)).1)
  have b := Finset.sum_le_sum (s := Finset.range (n+1))
    (fun k hk => (bound n k (Finset.mem_range.mp hk)).2)
  rw [e,(ends n).1] at a
  rw [e,(ends n).2] at b
  unfold S
  exact ⟨by linarith,a⟩

theorem limit : Tendsto (fun n => sines n (peak n)) atTop (𝓝 S) := by
  have m : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul π
  have l : Tendsto (fun n => S - mesh n) atTop (𝓝 S) := by
    simpa using (tendsto_const_nhds (x := S)).sub m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun n => (squeeze n).1) (fun n => (squeeze n).2.le)

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Strips
