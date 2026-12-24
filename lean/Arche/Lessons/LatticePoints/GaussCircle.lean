import Mathlib
open MeasureTheory Set Real
noncomputable section
namespace Arche.Lessons.LatticePoints.GaussCircle

def center (p : ℤ × ℤ) : ℂ := ⟨p.1,p.2⟩
def disc (r : ℝ) := {p : ℤ × ℤ | ‖center p‖ ≤ r}

lemma finiteDisc (r : ℝ) : (disc r).Finite := by
  apply ((finite_Icc (-⌈r⌉) ⌈r⌉).prod (finite_Icc (-⌈r⌉) ⌈r⌉)).subset
  intro p hp
  have bound (n : ℤ) (h : |(n : ℝ)| ≤ ‖center p‖) : n ∈ Icc (-⌈r⌉) ⌈r⌉ := by
    have t : |(n : ℝ)| ≤ ↑⌈r⌉ := h.trans (le_trans hp (Int.le_ceil r))
    exact abs_le.mp (by exact_mod_cast t : |n| ≤ ⌈r⌉)
  exact ⟨bound _ (Complex.abs_re_le_norm _),bound _ (Complex.abs_im_le_norm _)⟩

private def interval (i : ℤ) := Ico ((i : ℝ)-1/2) (i+1/2)
private def square (p : ℤ × ℤ) :=
  Complex.measurableEquivRealProd ⁻¹' (interval p.1 ×ˢ interval p.2)
private def nearest (z : ℂ) := (round z.re,round z.im)

private lemma inside (z : ℂ) (p : ℤ × ℤ) : z ∈ square p ↔ nearest z = p := by
  change z.re ∈ interval p.1 ∧ z.im ∈ interval p.2 ↔ _
  simp [interval, nearest, Prod.ext_iff, round_eq_iff]

private lemma area (p : ℤ × ℤ) : volume (square p) = 1 := by
  unfold square interval
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  ring_nf
  simp

private lemma radius (z : ℂ) : ‖z-center (nearest z)‖ ≤ √2/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,center,nearest]
  have h (x : ℝ) := sq_le_sq.mpr (show |x - ↑(round x)| ≤ |(1:ℝ)/2| by
    simpa using abs_sub_round x)
  nlinarith [h z.re,h z.im,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma diskArea {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.closedBall (0:ℂ) s) = π*s^2 := by
  rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs]
  change s^2*π=_
  ring

/-- geo.lattice.gauss-circle.proof -/
theorem gauss {r : ℝ} (hr : 0 ≤ r) :
    |((disc r).ncard : ℝ)-π*r^2| ≤ √2*π*r+π/2 := by
  classical
  let S := (finiteDisc r).toFinset
  let F := ⋃ p ∈ S, square p
  have dis : (↑S : Set (ℤ × ℤ)).PairwiseDisjoint square := by
    intro p _ q _ ne
    exact disjoint_left.mpr fun z a b => ne (((inside z p).mp a).symm.trans ((inside z q).mp b))
  have meas (p) (_ : p ∈ S) : MeasurableSet (square p) :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
  have size : volume.real F = (disc r).ncard := by
    rw [measureReal_biUnion_finset dis meas (by simp [area])]
    simp [Measure.real,area,S,Set.ncard_eq_toFinset_card _ (finiteDisc r)]
  have fin : volume F ≠ ⊤ := by
    unfold F
    rw [measure_biUnion_finset dis meas]
    simp [area]
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have upper : F ⊆ Metric.closedBall 0 (r+√2/2) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    have t : ‖center p‖ ≤ r := (finiteDisc r).mem_toFinset.mp hp
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [← (inside z p).mp hz] at t
    exact (norm_le_norm_sub_add z (center (nearest z))).trans (by linarith [radius z])
  have u := measureReal_mono (μ := volume) upper (by rw [Complex.volume_closedBall]; finiteness)
  rw [size,diskArea (by positivity)] at u
  rw [abs_le]
  constructor
  · by_cases h : √2/2 ≤ r
    · have lower : Metric.closedBall (0:ℂ) (r-√2/2) ⊆ F := by
        intro z hz
        rw [Metric.mem_closedBall,dist_zero_right] at hz
        refine mem_iUnion₂.mpr ⟨nearest z,(finiteDisc r).mem_toFinset.mpr ?_,(inside _ _).mpr rfl⟩
        change ‖center (nearest z)‖ ≤ r
        have t := norm_le_norm_sub_add (center (nearest z)) z
        rw [norm_sub_rev] at t
        linarith [radius z]
      have l := measureReal_mono lower fin
      rw [size,diskArea (sub_nonneg.mpr h)] at l
      nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (sq_nonneg (√2))]
    · have t : r^2 ≤ 1/2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left t Real.pi_pos.le,
        show 0 ≤ √2*π*r by positivity,show 0 ≤ ((disc r).ncard : ℝ) by positivity]
  · linarith [congrArg (π * ·) root]

end Arche.Lessons.LatticePoints.GaussCircle
