import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Shared
import Arche.Lessons.FourierPointwise.Kernel

/-! Step 3. Multiplication by sin(πx) telescopes the cosine sum (Kernel.D_sin). Differentiating the integrated kernel gives the first increasing interval. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Rising

open Set Metric Filter Topology
open scoped unitInterval
open Real Function _root_.MeasureTheory Shared Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.Shared (D D_cont)
open scoped Classical
set_option maxHeartbeats 650000


lemma slope (n : ℕ) (x : ℝ) : HasDerivAt (sines n) (π * (D n x - 1)) x := by
  have c := D_cont n
  have p : HasDerivAt (P n) (D n x) x := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : sines n = fun y => π * (P n y - y) := funext (sines_eq n)
  rw [e]
  exact (p.sub (hasDerivAt_id' x)).const_mul π

lemma identity (n : ℕ) (x : ℝ) :
    (D n x - 1) * sin (π*x) = 2 * sin (n * π*x) * cos ((n+1)*π*x) := by
  rw [sub_mul,D_sin,one_mul,sin_sub_sin]
  congr 3 <;> ring

lemma increasing {n : ℕ} (h : 1 ≤ n) : StrictMonoOn (sines n) (Icc 0 (peak n)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun x _ => (slope n x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have px := hx.1
  have g : (0:ℝ) < n := by exact_mod_cast h
  have v : ((n:ℝ)+1)*π*x < π/2 := by
    have e : ((n:ℝ)+1)*π*peak n = π/2 := by unfold peak; field_simp
    exact (mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < ((n:ℝ)+1)*π)).trans_eq e
  have w : (n:ℝ)*π*x < π := by nlinarith [mul_pos pi_pos px,pi_pos]
  have s := Real.sin_pos_of_pos_of_lt_pi (by positivity) w
  have c := Real.cos_pos_of_mem_Ioo (show ((n:ℝ)+1)*π*x ∈ Ioo (-(π/2)) (π/2)
    from ⟨lt_trans (by linarith [pi_pos]) (by positivity : 0 < ((n:ℝ)+1)*π*x),v⟩)
  have k := sin_pos px (hx.2.le.trans (peak_le n))
  rw [(slope n x).deriv]
  apply mul_pos pi_pos
  apply pos_of_mul_pos_left _ k.le
  rw [identity]
  positivity

theorem before {n : ℕ} (h : 1 ≤ n) {x : ℝ} (m : x ∈ Icc 0 (peak n)) :
    0 ≤ sines n x ∧ sines n x ≤ sines n (peak n) := by
  have a := (increasing h).monotoneOn
  have b := a (left_mem_Icc.mpr (peak_pos n).le) m m.1
  rw [show sines n 0 = 0 by simp [sines]] at b
  exact ⟨b,a m (right_mem_Icc.mpr (peak_pos n).le) m.2⟩

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Rising
