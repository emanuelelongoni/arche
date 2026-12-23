import Mathlib
open Set Filter Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.BrachistochroneCurve

/-! For the certificate of ana.variations.brachistochrone.proof: the end of the arc (step 1), the
cycloid as the graph of a function, and the convexity of L (step 2). -/

/-! ### Step 1: the function q -/

def q (θ : ℝ) := (θ - sin θ) / (1 - cos θ)

lemma half (θ : ℝ) : 1 - cos θ = 2 * sin (θ / 2) ^ 2 ∧
    sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
  have s := sin_two_mul (θ / 2)
  have c := cos_two_mul (θ / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at s c
  exact ⟨by linarith [sin_sq_add_cos_sq (θ / 2)], s⟩

lemma sinHalf {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) : 0 < sin (θ / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

lemma versine {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) : 0 < 1 - cos θ := by
  rw [(half θ).1]; have := sinHalf h; positivity

lemma numerator {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) :
    0 < 4 * sin (θ / 2) * (sin (θ / 2) - θ / 2 * cos (θ / 2)) := by
  have s := sinHalf h
  have p : 0 < θ / 2 := by linarith [h.1]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rcases lt_or_ge (θ / 2) (π / 2) with l | l
  · have c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], l⟩
    have t := lt_tan p l
    rw [tan_eq_sin_div_cos, lt_div_iff₀ c] at t
    exact t
  · exact (mul_nonpos_of_nonneg_of_nonpos p.le
      (cos_nonpos_of_pi_div_two_le_of_le l (by linarith [h.2, pi_pos]))).trans_lt s

lemma dq {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) :
    HasDerivAt q (4 * sin (θ / 2) * (sin (θ / 2) - θ / 2 * cos (θ / 2)) / (1 - cos θ) ^ 2) θ := by
  refine (((hasDerivAt_id' θ).sub (hasDerivAt_sin θ)).div ((hasDerivAt_cos θ).const_sub 1)
    (versine h).ne').congr_deriv ?_
  congr 1
  obtain ⟨c, s⟩ := half θ
  simp only [Pi.sub_apply]
  rw [neg_neg, c, s]
  linear_combination (4 * sin (θ / 2) ^ 2) * sin_sq_add_cos_sq (θ / 2)

lemma increasing : StrictMonoOn q (Ioo 0 (2 * π)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun θ h => (dq h).continuousAt.continuousWithinAt)
  intro θ h
  rw [interior_Ioo] at h
  rw [(dq h).deriv]
  exact div_pos (numerator h) (pow_pos (versine h) 2)

/-- q tends to 0 at 0. For 0 < θ < 1 we have q(θ) ≤ θ. -/
lemma small {θ : ℝ} (h : θ ∈ Ioo 0 1) : q θ ≤ θ := by
  have h' : θ ∈ Ioo 0 (2 * π) := ⟨h.1, by linarith [h.2, pi_gt_three]⟩
  unfold q
  rw [div_le_iff₀ (versine h')]
  have s := sin_gt_sub_cube h.1
  have c := mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_div_two_add_pow_four θ) h.1.le
  have k : θ ^ 3 * θ ^ 2 ≤ θ ^ 3 * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ h.1.le h.2.le) (pow_pos h.1 3).le
  have k0 := pow_pos h.1 3
  nlinarith

lemma onto {c : ℝ} (hc : 0 < c) : ∃ θ ∈ Ioo 0 (2 * π), q θ = c := by
  let l := min c 1 / 2
  let δ := 1 / (c + 1)
  have l0 : 0 < l := by positivity
  have l1 : l ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have δ0 : 0 < δ := by positivity
  have δ1 : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have pi3 := pi_gt_three
  have low : q l ≤ c := by
    have := small (θ := l) ⟨l0, by linarith⟩
    have : l ≤ c / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    linarith
  -- near 2π the numerator is at least π and the denominator at most δ²/2
  have hu : 2 * π - δ ∈ Ioo 0 (2 * π) := ⟨by linarith, by linarith⟩
  have high : c ≤ q (2 * π - δ) := by
    unfold q
    rw [le_div_iff₀ (versine hu), cos_two_pi_sub, sin_two_pi_sub]
    have s : 0 < sin δ := sin_pos_of_pos_of_lt_pi δ0 (by linarith)
    have k := one_sub_sq_div_two_le_cos (x := δ)
    have e : c * δ + δ = 1 := by unfold δ; field_simp
    have k1 : δ ^ 2 ≤ δ := by nlinarith
    nlinarith
  have cont : ContinuousOn q (Icc l (2 * π - δ)) := fun θ h =>
    (dq ⟨l0.trans_le h.1, h.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt
  obtain ⟨θ, h, e⟩ := intermediate_value_Icc (show l ≤ 2 * π - δ by linarith) cont ⟨low, high⟩
  exact ⟨θ, ⟨l0.trans_le h.1, h.2.trans_lt hu.2⟩, e⟩

/-- There are exactly one r and one θ. -/
theorem endpoint {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ioo 0 (2 * π) ∧
      p.1 * (p.2 - sin p.2) = b ∧ p.1 * (1 - cos p.2) = B := by
  obtain ⟨θ, h, e⟩ := onto (div_pos hb hB)
  have v := versine h
  refine ⟨(B / (1 - cos θ), θ), ⟨by positivity, h, ?_, by field_simp⟩, ?_⟩
  · dsimp only
    unfold q at e
    rw [div_eq_div_iff v.ne' hB.ne'] at e
    rw [div_mul_eq_mul_div, div_eq_iff v.ne']
    linarith
  · rintro ⟨r, η⟩ ⟨r0, hη, e1, e2⟩
    dsimp only at r0 hη e1 e2
    have w := versine hη
    have same : η = θ := increasing.injOn hη h (by
      rw [e, ← e1, ← e2]
      unfold q
      field_simp)
    subst same
    exact Prod.ext (by rw [← e2]; field_simp) rfl

/-! ### The cycloid as a graph -/

def X (r θ : ℝ) := r * (θ - sin θ)

lemma dX (r θ : ℝ) : HasDerivAt (X r) (r * (1 - cos θ)) θ :=
  ((hasDerivAt_id' θ).sub (hasDerivAt_sin θ)).const_mul r

lemma monoX {r : ℝ} (hr : 0 < r) : StrictMono (X r) := by
  intro x y h
  refine mul_lt_mul_of_pos_left ?_ hr
  have p : 0 < (y - x) / 2 := by linarith
  have k := abs_sin_lt_abs p.ne'
  rw [abs_of_pos p] at k
  have c := abs_cos_le_one ((y + x) / 2)
  have m : |sin ((y - x) / 2) * cos ((y + x) / 2)| < (y - x) / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) c).trans_lt k
  have e := sin_sub_sin y x
  have := (abs_lt.mp m).2
  linarith

lemma surjX {r : ℝ} (hr : 0 < r) : Function.Surjective (X r) := by
  have c : Continuous (X r) := continuous_iff_continuousAt.mpr fun θ => (dX r θ).continuousAt
  have t1 : Tendsto (fun θ : ℝ => r * (θ - 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hr
  have t2 : Tendsto (fun θ : ℝ => r * (θ + 1)) atBot atBot :=
    (tendsto_atBot_add_const_right _ _ tendsto_id).const_mul_atBot hr
  have b1 (θ) : r * (θ - 1) ≤ X r θ :=
    mul_le_mul_of_nonneg_left (by linarith [sin_le_one θ]) hr.le
  have b2 (θ) : X r θ ≤ r * (θ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [neg_one_le_sin θ]) hr.le
  exact c.surjective (tendsto_atTop_mono b1 t1) (tendsto_atBot_mono b2 t2)

/-- The parameter as a function of the place. -/
def Θ {r : ℝ} (hr : 0 < r) : ℝ ≃o ℝ :=
  ((monoX hr).orderIsoOfSurjective _ (surjX hr)).symm

lemma param {r : ℝ} (hr : 0 < r) (x : ℝ) : X r (Θ hr x) = x :=
  ((monoX hr).orderIsoOfSurjective _ (surjX hr)).apply_symm_apply x

lemma place {r : ℝ} (hr : 0 < r) (θ : ℝ) : Θ hr (X r θ) = θ :=
  ((monoX hr).orderIsoOfSurjective _ (surjX hr)).symm_apply_apply θ

lemma slopeOfInverse {r x : ℝ} (hr : 0 < r) {T : ℝ → ℝ} (c : Continuous T)
    (p : ∀ x, X r (T x) = x) (h : T x ∈ Ioo 0 (2 * π)) :
    HasDerivAt T (r * (1 - cos (T x)))⁻¹ x :=
  HasDerivAt.of_local_left_inverse c.continuousAt (dX r (T x)) (mul_pos hr (versine h)).ne'
    (.of_forall p)

/-! ### Step 2: the integrand -/

def L (z v : ℝ) := √((z⁻¹) ^ 2 + 4 * v ^ 2)

/-- L is the length of the vector (1/z, 2v). -/
lemma length (z v : ℝ) : L z v = ‖(⟨z⁻¹, 2 * v⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_mk]
  unfold L
  congr 1
  ring

/-- The length increases strictly with the first coordinate, if this is positive. -/
lemma firstCoordinate {x y v : ℝ} (hx : 0 < x) (h : x < y) :
    ‖(⟨x, v⟩ : ℂ)‖ < ‖(⟨y, v⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk]
  exact sqrt_lt_sqrt (add_nonneg (mul_self_nonneg x) (mul_self_nonneg v)) (by nlinarith)

/-- 1/z is strictly convex. -/
lemma inverse {x y s t : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (ht : 0 < t)
    (st : s + t = 1) (ne : x ≠ y) : (s * x + t * y)⁻¹ < s * x⁻¹ + t * y⁻¹ := by
  have p : 0 < s * x + t * y := by positivity
  have e : s * x⁻¹ + t * y⁻¹ - (s * x + t * y)⁻¹ =
      s * t * (x - y) ^ 2 / (x * y * (s * x + t * y)) := by
    obtain rfl : t = 1 - s := by linarith
    field_simp
    ring
  have q : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have : 0 < s * t * (x - y) ^ 2 / (x * y * (s * x + t * y)) :=
    div_pos (mul_pos (mul_pos hs ht) q) (by positivity)
  linarith

/-- L is convex, and strictly convex on a segment on which z is not constant. -/
theorem convex {x y s t : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (ht : 0 < t)
    (st : s + t = 1) (v w : ℝ) :
    L (s * x + t * y) (s * v + t * w) ≤ s * L x v + t * L y w ∧
    (x ≠ y → L (s * x + t * y) (s * v + t * w) < s * L x v + t * L y w) := by
  have p : 0 < s * x + t * y := by positivity
  have norm_convex : ‖(⟨s * x⁻¹ + t * y⁻¹, 2 * (s * v + t * w)⟩ : ℂ)‖ ≤ s * L x v + t * L y w := by
    have e : (⟨s * x⁻¹ + t * y⁻¹, 2 * (s * v + t * w)⟩ : ℂ) =
        s • (⟨x⁻¹, 2 * v⟩ : ℂ) + t • (⟨y⁻¹, 2 * w⟩ : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [e, length, length]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, norm_of_nonneg hs.le, norm_of_nonneg ht.le]
  have strict (ne : x ≠ y) : L (s * x + t * y) (s * v + t * w) < s * L x v + t * L y w := by
    rw [length]
    exact (firstCoordinate (inv_pos.mpr p) (inverse hx hy hs ht st ne)).trans_le norm_convex
  refine ⟨?_, strict⟩
  rcases eq_or_ne x y with rfl | ne
  · rw [length, show (s * x + t * x)⁻¹ = s * x⁻¹ + t * x⁻¹ by
      rw [← add_mul, ← add_mul, st, one_mul, one_mul]]
    exact norm_convex
  · exact (strict ne).le

/-- The tangent plane is below the graph, strictly where z differs. -/
theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v w : ℝ) :
    L x v + (-1 / (x ^ 3 * L x v) * (y - x) + 4 * v / L x v * (w - v)) ≤ L y w ∧
    (x ≠ y → L x v + (-1 / (x ^ 3 * L x v) * (y - x) + 4 * v / L x v * (w - v)) < L y w) := by
  let g := fun t : ℝ => L (x + t * (y - x)) (v + t * (w - v))
  have q : 0 < (x⁻¹) ^ 2 + 4 * v ^ 2 := by positivity
  have L0 : 0 < L x v := sqrt_pos.mpr q
  have d : HasDerivAt g (-1 / (x ^ 3 * L x v) * (y - x) + 4 * v / L x v * (w - v)) 0 := by
    have d1 : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).mul_const (y - x)).const_add x
    have d2 : HasDerivAt (fun t : ℝ => v + t * (w - v)) (w - v) 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).mul_const (w - v)).const_add v
    have e1 : x + 0 * (y - x) = x := by ring
    have e2 : v + 0 * (w - v) = v := by ring
    have h := (((d1.inv (by rw [e1]; exact hx.ne')).pow 2).add ((d2.pow 2).const_mul 4)).sqrt
      (by simpa [e1, e2] using q.ne')
    refine h.congr_deriv ?_
    have e3 : (fun t : ℝ => x + t * (y - x))⁻¹ 0 = x⁻¹ := by simp
    simp only [Pi.add_apply, Pi.pow_apply, e1, e2, e3, Nat.add_one_sub_one, pow_one]
    change _ / (2 * L x v) = _
    field_simp
    push_cast
    ring
  have g0 : g 0 = L x v := by simp [g]
  have g1 : g 1 = L y w := by simp [g]
  have slope : slope g 0 1 = L y w - L x v := by rw [slope_def_field, g0, g1]; simp
  have inside {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < x + t * (y - x) := by
    rcases ht.2.eq_or_lt with rfl | l
    · linarith
    · nlinarith [ht.1, mul_pos (sub_pos.mpr l) hx, mul_nonneg ht.1 hy.le]
  have mix (c d s t : ℝ) (st : s + t = 1) (x y : ℝ) :
      x + (s * c + t * d) * (y - x) = s * (x + c * (y - x)) + t * (x + d * (y - x)) := by
    linear_combination (-x) * st
  constructor
  · have C : ConvexOn ℝ (Icc 0 1) g := by
      refine convexOn_iff_forall_pos.mpr ⟨convex_Icc _ _, fun c hc d hd s t hs ht st => ?_⟩
      simp only [g, smul_eq_mul, mix c d s t st]
      exact (convex (inside hc) (inside hd) hs ht st _ _).1
    have := C.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one d
    linarith
  · intro ne
    have C : StrictConvexOn ℝ (Icc 0 1) g := by
      refine ⟨convex_Icc _ _, fun c hc d hd cd s t hs ht st => ?_⟩
      simp only [g, smul_eq_mul, mix c d s t st]
      refine (convex (inside hc) (inside hd) hs ht st _ _).2 fun e => cd ?_
      exact mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel e)
    have := C.lt_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one d
    linarith

end Arche.Lessons.Variations.BrachistochroneCurve
