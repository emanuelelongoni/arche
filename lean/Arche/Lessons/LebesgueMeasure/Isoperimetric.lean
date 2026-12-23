import Arche.Lessons.LebesgueMeasure.BrunnMinkowski
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.Isoperimetric

open scoped Pointwise
open Metric
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- The volume of the closed unit ball. -/
def unitVol (n : ℕ) := volume.real (closedBall (0 : Space n) 1)

/-- The number `P(A)`: the lower limit of the difference quotient of the volume
of the thickened set, with values in the extended real numbers. -/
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

/-- The inequality of Brunn and Minkowski, carried from coordinates to the
Euclidean space along the volume preserving identification. -/
private lemma euclidean (hn : 1 ≤ n) {A B : Set (Space n)} (ca : IsCompact A) (cb : IsCompact B)
    (na : A.Nonempty) (nb : B.Nonempty) :
    volume.real A ^ (1/(n:ℝ)) + volume.real B ^ (1/(n:ℝ)) ≤
      volume.real (A + B) ^ (1/(n:ℝ)) := by
  let e : Space n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have vol {S : Set (Space n)} (cs : IsCompact S) : volume.real (e '' S) = volume.real S := by
    have h := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (cs.image e.continuous).measurableSet.nullMeasurableSet
    have pre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (e '' S) = S := e.injective.preimage_image S
    rw [pre] at h
    rw [measureReal_def,measureReal_def,h]
  have h := BrunnMinkowski.brunnMinkowski hn (ca.image e.continuous) (cb.image e.continuous)
    (na.image e) (nb.image e)
  rwa [← image_add e,vol ca,vol cb,vol (ca.add cb)] at h

/-- `A + rB` is the set of all points at a distance of at most `r` from `A`. -/
theorem thickened {A : Set (Space n)} (ca : IsCompact A) (na : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    A + r • closedBall (0 : Space n) 1 = A + closedBall 0 r ∧
      A + closedBall 0 r = {x | infDist x A ≤ r} := by
  refine ⟨by rw [smul_unitClosedBall_of_nonneg hr],?_⟩
  ext x
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine (infDist_le_dist_of_mem ha).trans ?_
    simpa [dist_eq_norm] using hb
  · intro h
    obtain ⟨a,ha,e⟩ := ca.exists_infDist_eq_dist na x
    refine ⟨a,ha,x-a,?_,by simp⟩
    have h : infDist x A ≤ r := h
    rw [e,dist_eq_norm] at h
    simpa using h

/-- A closed ball with the volume of `A` exists. -/
theorem comparison (hn : 1 ≤ n) (A : Set (Space n)) :
    ∃ s : ℝ, 0 ≤ s ∧ volume.real (closedBall (0 : Space n) s) = volume.real A := by
  have u : 0 < unitVol n :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  have q : 0 ≤ volume.real A / unitVol n := div_nonneg measureReal_nonneg u.le
  refine ⟨(volume.real A / unitVol n) ^ ((n:ℝ)⁻¹),Real.rpow_nonneg q _,?_⟩
  rw [ballVol _ (Real.rpow_nonneg q _),Real.rpow_inv_natCast_pow q (by omega),
    div_mul_cancel₀ _ u.ne']

/-- ana.lebesgue.isoperimetric.proof, step 1. Compare the roots of the volumes
of the thickened body and of the thickened ball. -/
theorem thickening (hn : 1 ≤ n) {A : Set (Space n)} (ca : IsCompact A) (na : A.Nonempty)
    (x : Space n) {s : ℝ} (hs : 0 ≤ s) (hv : volume.real (closedBall x s) = volume.real A)
    {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x s + closedBall 0 r) ≤ volume.real (A + closedBall 0 r) := by
  have h := euclidean hn ca (isCompact_closedBall (0 : Space n) r) na ⟨0,by simpa using hr.le⟩
  rw [rootVol hn 0 hr.le,← hv,← thickBall hn x hs hr] at h
  exact (Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg
    (one_div_pos.mpr (Nat.cast_pos.mpr hn))).mp h

/-- ana.lebesgue.isoperimetric.proof. For a nonempty compact set `A` and a
closed ball of the same volume: the comparison of the thickened sets for all
`r > 0`, the comparison of the surfaces, and the formula for the ball. -/
theorem isoperimetric (hn : 1 ≤ n) {A : Set (Space n)} (ca : IsCompact A) (na : A.Nonempty)
    (x : Space n) {s : ℝ} (hs : 0 ≤ s) (hv : volume.real (closedBall x s) = volume.real A) :
    (∀ r : ℝ, 0 < r →
      volume.real (closedBall x s + closedBall 0 r) ≤ volume.real (A + closedBall 0 r)) ∧
    surface (closedBall x s) ≤ surface A ∧
    (0 < volume.real A → surface (closedBall x s) =
      ((n * unitVol n ^ (1 / (n:ℝ)) * volume.real A ^ (1 - 1 / (n:ℝ)) : ℝ) : EReal)) := by
  have first := fun r (hr : 0 < r) => thickening hn ca na x hs hv hr
  refine ⟨first,?_,fun pos => ?_⟩
  · refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hv]
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_right (first r hr) _) (le_of_lt hr))
  · rw [← hv] at pos ⊢
    exact ballSurface hn x hs pos

end
end Arche.Lessons.LebesgueMeasure.Isoperimetric
