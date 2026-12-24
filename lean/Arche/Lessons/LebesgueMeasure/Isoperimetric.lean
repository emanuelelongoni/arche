import Mathlib

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.Isoperimetric

open scoped Pointwise
open Metric
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def unitVol (n : ℕ) := volume.real (closedBall (0 : Space n) 1)

def surface (A : Set (Space n)) : EReal :=
  liminf (fun r : ℝ => (((volume.real (A + closedBall 0 r) - volume.real A) / r : ℝ) :
    EReal)) (𝓝[>] 0)

private lemma ballVol (x : Space n) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall x s) = s^n * unitVol n := by
  simpa [Space,unitVol] using Measure.addHaar_real_closedBall' volume x hs

private lemma rootVol (hn : 0 < n) (x : Space n) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall x s) ^ (1 / (n:ℝ)) = s * unitVol n ^ (1 / (n:ℝ)) := by
  have h : 0 ≤ unitVol n := measureReal_nonneg
  rw [ballVol x hs,Real.mul_rpow (pow_nonneg hs _) h,one_div,
    Real.pow_rpow_inv_natCast hs hn.ne']

/-- ana.lebesgue.isoperimetric.proof, step 1 for balls: equality of the roots. -/
theorem thickBall (hn : 0 < n) (x : Space n) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    volume.real (closedBall x s + closedBall 0 r) ^ (1 / (n:ℝ)) =
      volume.real (closedBall x s) ^ (1 / (n:ℝ)) + r * unitVol n ^ (1 / (n:ℝ)) := by
  rw [closedBall_add_closedBall hs hr.le,rootVol hn _ (add_nonneg hs hr.le),
    rootVol hn x hs,add_mul]

private lemma rate (x : Space n) {s : ℝ} (hs : 0 ≤ s) :
    surface (closedBall x s) = ((n * s^(n-1) * unitVol n : ℝ) : EReal) := by
  have deriv : HasDerivAt (fun r => (s+r)^n * unitVol n) (n * s^(n-1) * unitVol n) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add s).pow n).mul_const (unitVol n)
  have limit := (hasDerivAt_iff_tendsto_slope_zero.mp deriv).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun _ h => ne_of_gt h)
  apply Tendsto.liminf_eq
  apply EReal.tendsto_coe.mpr
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  rw [closedBall_add_closedBall hs pos.le,ballVol _ (add_nonneg hs pos.le),ballVol _ hs]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- ana.lebesgue.isoperimetric.proof, step 2 for the comparison ball.
Differentiate the thickened volume from the right and eliminate the radius. -/
theorem ballSurface (hn : 0 < n) (x : Space n) {s : ℝ} (hs : 0 ≤ s)
    (hv : 0 < volume.real (closedBall x s)) :
    surface (closedBall x s) =
      ((n * unitVol n ^ (1 / (n:ℝ)) *
        volume.real (closedBall x s) ^ (1 - 1 / (n:ℝ)) : ℝ) : EReal) := by
  rw [rate x hs]
  congr 1
  rw [Real.rpow_sub hv,Real.rpow_one,rootVol hn x hs]
  have hp := Real.rpow_pos_of_pos hv (1 / (n:ℝ))
  rw [rootVol hn x hs] at hp
  rw [← mul_div_assoc, eq_div_iff hp.ne',ballVol x hs]
  have eq : s^(n-1)*s = s^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  linear_combination (n:ℝ) * unitVol n * unitVol n ^ (1 / (n:ℝ)) * eq

end
end Arche.Lessons.LebesgueMeasure.Isoperimetric
