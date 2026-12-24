import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! Lattice points in discs, for step 1 of nt.units.class-number-formula.proof: a disc of radius `r`
contains `π r² / covolume + O(r)` points of a lattice. A copy of the fundamental parallelogram is
attached to each point. -/

open MeasureTheory Set Real
noncomputable section
namespace Arche.Lessons.NumberFieldUnits.ClassNumberLattice

variable (v w : ℂ)
/-- The point `m v + n w`. -/
def point (p : ℤ × ℤ) : ℂ := p.1*v + p.2*w
/-- The lattice points in the disc of radius `r`. -/
def disc (r : ℝ) : Set (ℤ × ℤ) := {p | ‖point v w p‖ ≤ r}
/-- The oriented area of the fundamental parallelogram. -/
def area : ℝ := v.re*w.im - v.im*w.re

/-- Coordinates: `x + iy ↦ x v + y w`. -/
def coord : ℂ →ₗ[ℝ] ℂ where
  toFun z := z.re*v + z.im*w
  map_add' x y := by simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add]; ring
  map_smul' c x := by
    rw [Complex.smul_re, Complex.smul_im, RingHom.id_apply, Complex.real_smul, smul_eq_mul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring

lemma det_coord : LinearMap.det (coord v w) = area v w := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coord, area]
  ring

/-- The unit square attached to `p`. -/
def square (p : ℤ × ℤ) : Set ℂ := {z | ⌊z.re⌋ = p.1 ∧ ⌊z.im⌋ = p.2}

lemma square_eq (p : ℤ × ℤ) : square p = Complex.measurableEquivRealProd ⁻¹'
    (Ico (p.1:ℝ) (p.1+1) ×ˢ Ico (p.2:ℝ) (p.2+1)) := by
  ext z
  change ⌊z.re⌋ = p.1 ∧ ⌊z.im⌋ = p.2 ↔ z.re ∈ Ico (p.1:ℝ) (p.1+1) ∧ z.im ∈ Ico (p.2:ℝ) (p.2+1)
  rw [Int.floor_eq_iff, Int.floor_eq_iff]
  rfl

lemma square_measurable (p : ℤ × ℤ) : MeasurableSet (square p) := by
  rw [square_eq]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

lemma square_volume (p : ℤ × ℤ) : volume (square p) = 1 := by
  rw [square_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

/-- A point of the parallelogram attached to `p` has distance at most `|v| + |w|` from `p`. -/
lemma near {z : ℂ} {p : ℤ × ℤ} (h : z ∈ square p) :
    ‖coord v w z - point v w p‖ ≤ ‖v‖ + ‖w‖ := by
  have e : coord v w z - point v w p
      = ((Int.fract z.re : ℝ) : ℂ)*v + ((Int.fract z.im : ℝ) : ℂ)*w := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, h.1, h.2]
    simp only [coord, point, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Int.abs_fract]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

variable {v w}

lemma finiteDisc (h : area v w ≠ 0) (r : ℝ) : (disc v w r).Finite := by
  -- the coordinates are bounded, by Cramer's rule
  let B := |area v w|⁻¹*(2*(‖v‖ + ‖w‖)*r)
  apply ((finite_Icc (-⌈B⌉) ⌈B⌉).prod (finite_Icc (-⌈B⌉) ⌈B⌉)).subset
  intro p hp
  have hp : ‖point v w p‖ ≤ r := hp
  set q := point v w p with hq
  have qr : q.re = p.1*v.re + p.2*w.re := by simp [hq, point]
  have qi : q.im = p.1*v.im + p.2*w.im := by simp [hq, point]
  have r0 : 0 ≤ r := (norm_nonneg _).trans hp
  have bound (n : ℤ) (u : ℂ) (hu : ‖u‖ ≤ ‖v‖ + ‖w‖) (e : |(n:ℝ)*area v w| = |q.re*u.im - q.im*u.re|) :
      n ∈ Icc (-⌈B⌉) ⌈B⌉ := by
    have b1 : |q.re*u.im - q.im*u.re| ≤ 2*(‖v‖ + ‖w‖)*r := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul ((Complex.abs_re_le_norm q).trans hp)
        ((Complex.abs_im_le_norm u).trans hu) (abs_nonneg _) r0
      have h2 := mul_le_mul ((Complex.abs_im_le_norm q).trans hp)
        ((Complex.abs_re_le_norm u).trans hu) (abs_nonneg _) r0
      linarith
    have b2 : |(n:ℝ)| ≤ B := by
      rw [abs_mul] at e
      rw [← e] at b1
      change _ ≤ |area v w|⁻¹*_
      rw [le_inv_mul_iff₀ (abs_pos.mpr h)]
      linarith
    exact abs_le.mp (by exact_mod_cast b2.trans (Int.le_ceil B) : |n| ≤ ⌈B⌉)
  refine ⟨bound p.1 w (by linarith [norm_nonneg v]) ?_, bound p.2 v (by linarith [norm_nonneg w]) ?_⟩
  · congr 1; rw [qr, qi, area]; ring
  · rw [← abs_neg]; congr 1; rw [qr, qi, area]; ring

/-- The area of the preimage of a disc. -/
lemma preimageArea (h : area v w ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (coord v w ⁻¹' Metric.closedBall 0 s) = π*s^2/|area v w| ∧
    volume (coord v w ⁻¹' Metric.closedBall 0 s) ≠ ⊤ := by
  have e : volume (coord v w ⁻¹' Metric.closedBall 0 s)
      = ENNReal.ofReal |(area v w)⁻¹| * volume (Metric.closedBall (0:ℂ) s) := by
    rw [Measure.addHaar_preimage_linearMap _ (by rwa [det_coord]), det_coord]
  refine ⟨?_, by rw [e, Complex.volume_closedBall]; finiteness⟩
  rw [Measure.real, e, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
  change _*(s^2*π) = _
  field_simp

/-- The number of lattice points in a disc is `π r² / covolume` up to `O(r)`. -/
theorem count (h : area v w ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    |((disc v w r).ncard : ℝ) - (π*r^2/|area v w|)|
      ≤ π*(2*(‖v‖ + ‖w‖)*r + (‖v‖ + ‖w‖)^2)/|area v w| := by
  classical
  set d := ‖v‖ + ‖w‖ with hd
  have d0 : 0 ≤ d := by positivity
  have A0 : 0 < |area v w| := abs_pos.mpr h
  let S := (finiteDisc h r).toFinset
  let F := ⋃ p ∈ S, square p
  have dis : (↑S : Set (ℤ × ℤ)).PairwiseDisjoint square := by
    intro p _ q _ ne
    exact disjoint_left.mpr fun z a b =>
      ne (Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2))
  have size : volume F = (disc v w r).ncard := by
    rw [measure_biUnion_finset dis fun p _ => square_measurable p]
    simp [square_volume, S, Set.ncard_eq_toFinset_card _ (finiteDisc h r)]
  have sizeR : volume.real F = (disc v w r).ncard := by rw [Measure.real, size]; simp
  have fin : volume F ≠ ⊤ := by rw [size]; simp
  -- the union of the parallelograms is contained in the disc of radius `r + d`
  have upper : F ⊆ coord v w ⁻¹' Metric.closedBall 0 (r + d) := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    have t : ‖point v w p‖ ≤ r := (finiteDisc h r).mem_toFinset.mp hp
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have := norm_le_norm_sub_add (coord v w z) (point v w p)
    linarith [near v w hz]
  have u := measureReal_mono upper (preimageArea h (by positivity : 0 ≤ r + d)).2
  rw [sizeR, (preimageArea h (by positivity)).1] at u
  have split (x : ℝ) : π*(r^2 + x)/|area v w| = π*r^2/|area v w| + π*x/|area v w| := by ring
  rw [abs_le]
  constructor
  · by_cases hdr : d ≤ r
    · -- and it contains the disc of radius `r - d`
      have lower : coord v w ⁻¹' Metric.closedBall 0 (r - d) ⊆ F := by
        intro z hz
        rw [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz
        have hs : z ∈ square (⌊z.re⌋, ⌊z.im⌋) := ⟨rfl, rfl⟩
        refine mem_iUnion₂.mpr ⟨_, (finiteDisc h r).mem_toFinset.mpr ?_, hs⟩
        change ‖point v w _‖ ≤ r
        have t := norm_le_norm_sub_add (point v w (⌊z.re⌋, ⌊z.im⌋)) (coord v w z)
        rw [norm_sub_rev] at t
        linarith [near v w hs]
      have l := measureReal_mono lower fin
      rw [sizeR, (preimageArea h (sub_nonneg.mpr hdr)).1,
        show (r-d)^2 = r^2 + (-2*d*r + d^2) by ring, split] at l
      have : π*(2*d*r + d^2)/|area v w| + π*(-2*d*r + d^2)/|area v w| = π*(2*d^2)/|area v w| := by
        ring
      have : 0 ≤ π*(2*d^2)/|area v w| := by positivity
      linarith
    · have : π*r^2/|area v w| ≤ π*(2*d*r + d^2)/|area v w| := by
        have : r^2 ≤ 2*d*r + d^2 := by nlinarith
        gcongr
      have : (0:ℝ) ≤ (disc v w r).ncard := by positivity
      linarith
  · rw [show (r+d)^2 = r^2 + (2*d*r + d^2) by ring, split] at u
    linarith
end Arche.Lessons.NumberFieldUnits.ClassNumberLattice
