import Arche.Lessons.Triangles.SquareRoots
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! `geo.triangles.pedal.proof`: the feet as complex numbers. -/

noncomputable section
namespace Arche.Lessons.Triangles.Pedal
open Complex ComplexConjugate Centres SquareRoots MeasureTheory

/-- The area of a triangle: the measure of the convex hull of its vertices. -/
def area (x y z : ℂ) : ℝ := (volume (convexHull ℝ ({x, y, z} : Set ℂ))).toReal

/-- `d` is the foot of the perpendicular from `p` to the line `x y`. -/
def IsFoot (d p x y : ℂ) : Prop := d ∈ line x y ∧ ((p - d) * conj (y - x)).re = 0

/-- The signed area of three points; its sign is their orientation. -/
def signedArea (x y z : ℂ) : ℝ := (conj (y - x) * (z - x)).im / 2

lemma signedArea_eq (x y z : ℂ) : signedArea x y z = det x y z / 2 := by
  simp [signedArea, det]; ring

/-! ### The area is the absolute value of the signed area -/

/-- The real linear map with `1 ↦ p` and `I ↦ q`. -/
def lin (p q : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  { toFun := fun z => z.re * p + z.im * q
    map_add' := by intro z w; simp only [add_re, add_im]; push_cast; ring
    map_smul' := by intro t z; simp; ring }

lemma lin_apply (p q z : ℂ) : lin p q z = z.re * p + z.im * q := rfl

lemma det_lin (p q : ℂ) : LinearMap.det (lin p q) = p.re * q.im - p.im * q.re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lin_apply, Complex.coe_basisOneI_repr]
  ring

/-- The triangle with the corners `0`, `1`, `I`. -/
def std : Set ℂ := convexHull ℝ {0, 1, I}

lemma volume_hull (x y z : ℂ) : volume (convexHull ℝ ({x, y, z} : Set ℂ)) =
    ENNReal.ofReal |det x y z| * volume std := by
  have h : convexHull ℝ ({x, y, z} : Set ℂ) = (fun w => x + w) '' (lin (y-x) (z-x) '' std) := by
    have e : (fun w => x + w) '' (lin (y-x) (z-x) '' std) =
        (AffineEquiv.constVAdd ℝ ℂ x).toAffineMap '' ((lin (y-x) (z-x)).toAffineMap '' std) := by
      simp [vadd_eq_add]
    rw [e, std, AffineMap.image_convexHull, AffineMap.image_convexHull]
    congr 1
    simp [Set.image_insert_eq, lin_apply]
  rw [h, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, det_lin]
  rfl

lemma mem_std (z : ℂ) : z ∈ std ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1 := by
  constructor
  · intro hz
    have hc : Convex ℝ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1} := by
      rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ s t hs ht hst
      simp only [Set.mem_ofPred, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
      refine ⟨by positivity, by positivity, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left x3 hs, mul_le_mul_of_nonneg_left y3 ht]
    refine convexHull_min ?_ hc hz
    rintro x (rfl | rfl | rfl) <;> simp
  · rintro ⟨h1, h2, h3⟩
    have m : ∀ x ∈ ({0, 1, I} : Set ℂ), x ∈ std := fun x hx => subset_convexHull ℝ _ hx
    have := (convex_convexHull ℝ ({0, 1, I} : Set ℂ)).sum_mem (t := Finset.univ)
      (w := ![1 - z.re - z.im, z.re, z.im]) (z := ![0, 1, I])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; fin_cases i <;> simp <;> exact m _ (by simp))
    simpa [std, Fin.sum_univ_three, re_add_im] using this

lemma volume_std : volume std = ENNReal.ofReal (1/2) := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have e : std = Complex.measurableEquivRealProd ⁻¹'
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    ext z; rw [mem_std]; rfl
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hm]
  have sl : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) =
      (Set.Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        p.1 + p.2 ≤ 1} = Set.Icc 0 (1 - x) by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_Icc]
          exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩,
        Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        p.1 + p.2 ≤ 1} = ∅ by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          exact fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩, measure_empty]
  simp_rw [sl]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]; simp; norm_num
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa using hx.2

/-- The area of a triangle is the absolute value of its signed area. -/
theorem area_eq (x y z : ℂ) : area x y z = |signedArea x y z| := by
  rw [area, volume_hull, volume_std, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity), signedArea_eq, abs_div]
  norm_num; ring

/-! ### Step 1: the feet on the unit circle -/

/-- A point has only one foot on a line. -/
lemma IsFoot.unique {d e p x y : ℂ} (h : x ≠ y) (hd : IsFoot d p x y) (he : IsFoot e p x y) :
    d = e := by
  obtain ⟨⟨s, rfl⟩, h1⟩ := hd
  obtain ⟨⟨t, rfl⟩, h2⟩ := he
  have hn : normSq (y - x) ≠ 0 := by simpa [normSq_eq_zero, sub_eq_zero] using h.symm
  have : (s - t) * normSq (y - x) = 0 := by
    rw [normSq_apply]
    simp [mul_re, -mul_eq_zero] at h1 h2 ⊢
    linear_combination h2 - h1
  rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hn)]

def foot (p b c : ℂ) : ℂ := (p + b + c - b * c * conj p) / 2

section
variable {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
include hb hc

/-- Step 1: the line `bc` consists of the `z` with `z + b c z̄ = b + c`. -/
lemma line_unit (h : b ≠ c) (z : ℂ) : z ∈ line b c ↔ z + b*c*conj z = b + c := by
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have e : (2 * I * det b c z : ℂ) = (c - b) * (b + c - z - b*c*conj z) / (b*c) := by
    have : (2 * I * det b c z : ℂ) = conj (c-b) * (z-b) - (c-b) * conj (z-b) := by
      apply Complex.ext <;> simp [det] <;> ring
    rw [this, map_sub, map_sub, conj_inv hb, conj_inv hc]
    field_simp; ring
  rw [mem_line h]
  constructor
  · intro h0
    rw [h0, ofReal_zero, mul_zero, eq_comm, div_eq_zero_iff, or_iff_left (mul_ne_zero b0 c0),
      mul_eq_zero, or_iff_right (sub_ne_zero.2 h.symm)] at e
    linear_combination -e
  · intro h0
    rw [show b + c - z - b*c*conj z = 0 by linear_combination -h0, mul_zero, zero_div] at e
    simpa using e

/-- Step 1: `z` is perpendicular to `c - b` if `z = b c z̄`. -/
lemma perp_unit (z : ℂ) (h : z = b*c*conj z) : (z * conj (c - b)).re = 0 := by
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have : ((z * conj (c - b)).re : ℂ) = 0 := by
    rw [re_eq_add_conj, map_mul, conj_conj, map_sub, conj_inv hb, conj_inv hc, h]
    simp only [map_mul, conj_conj, conj_inv hb, conj_inv hc]
    field_simp
    linear_combination (-(b - c)) * h
  exact_mod_cast this

/-- Step 1: the foot of the perpendicular from `p` to `bc`. -/
lemma foot_isFoot (h : b ≠ c) (p : ℂ) : IsFoot (foot p b c) p b c := by
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have k : b*c*conj (foot p b c) = (b*c*conj p + c + b - p)/2 := by
    simp only [foot, map_div₀, map_sub, map_add, map_mul, conj_conj, conj_inv hb, conj_inv hc,
      map_ofNat]
    field_simp
  refine ⟨(line_unit hb hc h _).2 ?_, perp_unit hb hc _ ?_⟩
  · rw [k, foot]; ring
  · rw [map_sub, mul_sub, k, foot]; ring

end

/-! ### Step 2: the signed area of the feet -/

lemma signed_T (x y z : ℂ) : (signedArea x y z : ℂ) =
    1/(4*I) * (conj (y - x) * (z - x) - conj (conj (y - x) * (z - x))) := by
  rw [signedArea, ofReal_div, im_eq_sub_conj]; push_cast; ring

/-- Step 2: the factor `(1 - |p|²)/4`. -/
lemma step2 {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (p : ℂ) :
    signedArea (foot p b c) (foot p c a) (foot p a b) = (1 - ‖p‖^2)/4 * signedArea a b c := by
  have a0 := unit_ne ha
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have pp : p * conj p = (‖p‖^2 : ℝ) := by rw [mul_conj, normSq_eq_norm_sq]
  have T0 : conj (b - a) * (c - a) - conj (conj (b - a) * (c - a)) =
      (a-b)*(c-a)*(c-b)/(a*b*c) := by
    simp only [map_sub, map_mul, map_inv₀, inv_inv, conj_inv ha, conj_inv hb, conj_inv hc]
    field_simp; ring
  have d1 : foot p c a - foot p b c = (a-b)*(1-c*conj p)/2 := by unfold foot; ring
  have d2 : foot p a b - foot p b c = (a-c)*(1-b*conj p)/2 := by unfold foot; ring
  have T1 : conj (foot p c a - foot p b c) * (foot p a b - foot p b c) =
      (a-b)*(c-a)/(4*a*b*c) * (c - p - b*c*conj p + b*(‖p‖^2 : ℝ)) := by
    rw [d1, d2, ← pp]
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, conj_conj, conj_inv ha,
      conj_inv hb, conj_inv hc]
    field_simp; ring
  have T2 : conj (conj (foot p c a - foot p b c) * (foot p a b - foot p b c)) =
      (a-b)*(c-a)/(4*a*b*c) * (b - p - b*c*conj p + c*(‖p‖^2 : ℝ)) := by
    rw [d1, d2, ← pp]
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, map_inv₀, inv_inv, conj_conj, conj_inv ha,
      conj_inv hb, conj_inv hc]
    field_simp; ring
  have : (signedArea (foot p b c) (foot p c a) (foot p a b) : ℂ) =
      (((1 - ‖p‖^2)/4 * signedArea a b c : ℝ) : ℂ) := by
    rw [signed_T, T2, T1, ofReal_mul, signed_T, T0]
    push_cast; ring
  exact_mod_cast this

/-! ### Step 3: the claims in the first scale -/

lemma IsFoot.sim {k : ℂ} (m : ℂ) {d p x y : ℂ} (h : IsFoot d p x y) :
    IsFoot (k*d+m) (k*p+m) (k*x+m) (k*y+m) := by
  obtain ⟨⟨t, ht⟩, h2⟩ := h
  refine ⟨⟨t, by rw [ht]; ring⟩, ?_⟩
  have : (k*p+m - (k*d+m)) * conj (k*y+m - (k*x+m)) =
      (normSq k : ℂ) * ((p - d) * conj (y - x)) := by
    rw [← mul_conj]; simp only [map_sub, map_add, map_mul]; ring
  rw [this, re_ofReal_mul, h2, mul_zero]

/-- The feet of a point after the change of scale. -/
lemma feet {a b c o p d e f : ℂ} {R : ℝ} (T : Triangle a b c) (C : IsCircumcircle a b c o R)
    (hd : IsFoot d p b c) (he : IsFoot e p c a) (hf : IsFoot f p a b) :
    ∃ k m : ℂ, k ≠ 0 ∧ ‖k‖ = 1 / R ∧ k * o + m = 0 ∧
      ‖k*a+m‖ = 1 ∧ ‖k*b+m‖ = 1 ∧ ‖k*c+m‖ = 1 ∧
      k*d+m = foot (k*p+m) (k*b+m) (k*c+m) ∧ k*e+m = foot (k*p+m) (k*c+m) (k*a+m) ∧
      k*f+m = foot (k*p+m) (k*a+m) (k*b+m) := by
  obtain ⟨k, m, hk, hkR, ho, h1, h2, h3⟩ := normalise T C
  have T' := T.sim m hk
  exact ⟨k, m, hk, hkR, ho, h1, h2, h3,
    (hd.sim m).unique T'.rot.ne (foot_isFoot h2 h3 T'.rot.ne _),
    (he.sim m).unique T'.rot.rot.ne (foot_isFoot h3 h1 T'.rot.rot.ne _),
    (hf.sim m).unique T'.ne (foot_isFoot h1 h2 T'.ne _)⟩

lemma exists_foot {x y : ℂ} (h : x ≠ y) (p : ℂ) : ∃! d, IsFoot d p x y := by
  have hn : normSq (y - x) ≠ 0 := by simpa [normSq_eq_zero, sub_eq_zero] using h.symm
  refine ⟨x + (((p - x) * conj (y - x)).re / normSq (y - x) : ℝ) * (y - x), ⟨⟨_, rfl⟩, ?_⟩,
    fun e he => he.unique h ⟨⟨_, rfl⟩, ?_⟩⟩
  all_goals
    rw [← sub_sub, sub_mul, mul_assoc, mul_conj, sub_re, ← ofReal_mul, ofReal_re,
      div_mul_cancel₀ _ hn, sub_self]

/-- `geo.triangles.pedal.proof`, for every triangle and every point. -/
theorem pedal (a b c o p d e f : ℂ) (R : ℝ) (T : Triangle a b c)
    (C : IsCircumcircle a b c o R) (hd : IsFoot d p b c) (he : IsFoot e p c a)
    (hf : IsFoot f p a b) :
    area d e f = |R^2 - dist o p ^ 2| / (4*R^2) * area a b c ∧
    (dist o p < R → 0 < signedArea d e f * signedArea a b c) ∧
    (R < dist o p → signedArea d e f * signedArea a b c < 0) ∧
    (area d e f = 0 ↔ dist o p = R) ∧ (Collinear ℝ ({d, e, f} : Set ℂ) ↔ dist o p = R) := by
  have hR := C.pos T
  obtain ⟨k, m, hk, hkR, ho, h1, h2, h3, kd, ke, kf⟩ := feet T C hd he hf
  have hS : signedArea a b c ≠ 0 := by
    rw [signedArea_eq]; exact div_ne_zero (triangle_iff.1 T) two_ne_zero
  have main : signedArea d e f = (R^2 - dist o p ^ 2)/(4*R^2) * signedArea a b c := by
    have s := step2 h1 h2 h3 (k*p+m)
    have dp : ‖k*p+m‖ = 1/R * dist o p := by
      rw [← hkR, ← dist_sim k m o p, ho, dist_zero_left]
    rw [← kd, ← ke, ← kf, dp] at s
    simp only [signedArea_eq, det_sim, hkR] at s ⊢
    field_simp at s ⊢
    linarith
  have hS2 : 0 < signedArea a b c * signedArea a b c := mul_self_pos.2 hS
  have hq : (0:ℝ) < 4*R^2 := by positivity
  have h0 := dist_nonneg (x := o) (y := p)
  have prod : signedArea d e f * signedArea a b c =
      (R^2 - dist o p ^ 2)/(4*R^2) * (signedArea a b c * signedArea a b c) := by
    rw [main]; ring
  have zero : signedArea d e f = 0 ↔ dist o p = R := by
    rw [main, mul_eq_zero, or_iff_left hS, div_eq_zero_iff, or_iff_left hq.ne', sub_eq_zero,
      sq_eq_sq₀ hR.le h0, eq_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [area_eq, area_eq, main, abs_mul, abs_div, abs_of_pos hq]
  · intro h
    rw [prod]
    exact mul_pos (div_pos (by nlinarith) hq) hS2
  · intro h
    rw [prod]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by nlinarith) hq) hS2
  · rw [area_eq, abs_eq_zero, zero]
  · rw [← zero, signedArea_eq, div_eq_zero_iff, or_iff_left two_ne_zero, ← not_iff_not]
    exact triangle_iff

end Arche.Lessons.Triangles.Pedal
