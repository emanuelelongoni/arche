import Mathlib
import Arche.Lessons.Haar.SuTwoModel
import Arche.Lessons.LebesgueMeasure.Polar

/-! The mean on SU(2) as the mean over the unit sphere in four dimensions, and Weyl's formula:
top.haar.su-two.proof, step 1. -/

noncomputable section
namespace Arche.Lessons.Haar.SuTwoMean
open MeasureTheory Measure SuTwoModel Set
open scoped ComplexConjugate Real ENNReal Pointwise ComplexOrder

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : E4) 1
/-- The surface measure of ana.lebesgue.polar. -/
abbrev σ : Measure S := (volume : Measure E4).toSphere

/-! ### Rotations preserve the measure of the sphere -/

section Rotation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear isometry as a map of the unit sphere. -/
def turnSphere (φ : E ≃ₗᵢ[ℝ] E) (s : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨φ s, by rw [mem_sphere_zero_iff_norm, φ.norm_map]; exact mem_sphere_zero_iff_norm.mp s.2⟩

lemma turn_cont (φ : E ≃ₗᵢ[ℝ] E) : Continuous (turnSphere φ) :=
  (φ.continuous.comp continuous_subtypeVal).subtype_mk _

lemma turn_measure [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (turnSphere φ)
    (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(turn_cont φ).measurable, ?_⟩
  ext T hT
  rw [map_apply (turn_cont φ).measurable hT, toSphere_apply' _ hT,
    toSphere_apply' _ ((turn_cont φ).measurable hT)]
  congr 1
  have e : Ioo (0:ℝ) 1 • (Subtype.val '' (turnSphere φ ⁻¹' T)) =
      φ ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' T)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨r, hr, φ s, ⟨_, hs, rfl⟩, (map_smul φ r s.1).symm⟩
    · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, h⟩
      refine ⟨r, hr, φ.symm s, ⟨turnSphere φ.symm s, ?_, rfl⟩, ?_⟩
      · change turnSphere φ (turnSphere φ.symm s) ∈ T
        rwa [show turnSphere φ (turnSphere φ.symm s) = s from Subtype.ext (φ.apply_symm_apply _)]
      · apply φ.injective
        change φ (r • φ.symm s) = φ x
        rw [map_smul, φ.apply_symm_apply]; exact h
  rw [e]
  exact (φ.measurePreserving).measure_preimage_equiv (f := φ.toMeasurableEquiv) _

end Rotation

/-! ### The group is the sphere -/

def ca (x : E4) : ℂ := ⟨x 0, x 1⟩
def cb (x : E4) : ℂ := ⟨x 2, x 3⟩
/-- The point of four-dimensional space with the complex coordinates `a`, `b`. -/
def ofPair (a b : ℂ) : E4 := !₂[a.re, a.im, b.re, b.im]

lemma norm_pair (x : E4) : Complex.normSq (ca x) + Complex.normSq (cb x) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [ca, cb, Complex.normSq_mk, Real.norm_eq_abs, sq_abs]
  ring

/-- The matrix whose first column is the point of the sphere. -/
def pt (s : S) : G := mat (ca s) (cb s) (by
  rw [norm_pair, mem_sphere_zero_iff_norm.mp s.2, one_pow])

lemma pt_cont : Continuous pt := by
  have c (i : Fin 4) : Continuous fun s : S => s.1 i := by fun_prop
  have h1 : Continuous fun s : S => ca s := by
    have : (fun s : S => ca s) = fun s : S => (s.1 0 : ℂ) + (s.1 1 : ℂ) * Complex.I := by
      funext s; exact Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have h2 : Continuous fun s : S => cb s := by
    have : (fun s : S => cb s) = fun s : S => (s.1 2 : ℂ) + (s.1 3 : ℂ) * Complex.I := by
      funext s; exact Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- Multiplication by `g` from the left, as a linear map of the first columns. -/
def leftMap (g : G) : E4 →ₗᵢ[ℝ] E4 where
  toFun x := ofPair (g.1 0 0 * ca x - conj (g.1 1 0) * cb x) (g.1 1 0 * ca x + conj (g.1 0 0) * cb x)
  map_add' x y := by
    ext i; fin_cases i <;> simp [ofPair, ca, cb] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [ofPair, ca, cb] <;> ring
  norm_map' x := by
    change ‖ofPair _ _‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_pair, ← norm_pair]
    have h := (entries g).2.2
    simp only [Complex.normSq_apply] at h
    simp [ofPair, ca, cb, Complex.normSq_apply]
    linear_combination (x 0^2 + x 1^2 + x 2^2 + x 3^2) * h

def left (g : G) : E4 ≃ₗᵢ[ℝ] E4 := (leftMap g).toLinearIsometryEquiv rfl

lemma left_pt (g : G) (s : S) : g * pt s = pt (turnSphere (left g) s) := by
  have h1 : ca (turnSphere (left g) s).1 = g.1 0 0 * ca s - conj (g.1 1 0) * cb s := rfl
  have h2 : cb (turnSphere (left g) s).1 = g.1 1 0 * ca s + conj (g.1 0 0) * cb s := rfl
  apply Subtype.ext
  change g.1 * !![_, _; _, _] = !![ca (turnSphere (left g) s).1, -conj (cb (turnSphere (left g) s).1);
    cb (turnSphere (left g) s).1, conj (ca (turnSphere (left g) s).1)]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, (entries g).1, (entries g).2.1] <;> ring

lemma mass : σ univ ≠ 0 ∧ σ univ ≠ ∞ :=
  ⟨fun h => toSphere_ne_zero (volume : Measure E4) (measure_univ_eq_zero.mp h), measure_ne_top _ _⟩

lemma mass_pos : 0 < σ.real univ := ENNReal.toReal_pos mass.1 mass.2

lemma sphere_int (f : C(G, ℂ)) : Integrable (fun s => f (pt s)) σ :=
  (f.continuous.comp pt_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mean over the sphere. -/
def sphereMean : Mean.Z G →ₗ[ℂ] ℂ where
  toFun f := ((σ.real univ)⁻¹ : ℝ) * ∫ s, f (pt s) ∂σ
  map_add' f h := by
    rw [← mul_add]; congr 1; exact integral_add (sphere_int f) (sphere_int h)
  map_smul' c f := by
    change _ * ∫ s, c * f (pt s) ∂σ = c * _
    rw [integral_const_mul]; ring

/-- top.haar.su-two.proof, step 1. The mean over the sphere is invariant, so it is the mean
on the group. -/
theorem sphereGood : Mean.Good sphereMean where
  unit := by
    change (((σ.real univ)⁻¹ : ℝ) : ℂ) * ∫ s, (1:ℂ) ∂σ = 1
    rw [integral_const, Complex.real_smul, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ mass_pos.ne',
      Complex.ofReal_one]
  pos f h := mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr mass_pos.le))
    (Shared.nonneg σ fun s => h _)
  left g f := by
    change _ * ∫ s, f (g * pt s) ∂σ = _ * ∫ s, f (pt s) ∂σ
    congr 1
    simp_rw [left_pt]
    have k : σ.map (turnSphere (left g)) = σ := (turn_measure (left g)).map_eq
    conv_rhs => rw [← k]
    exact (integral_map (f := fun s => f (pt s)) (turn_cont _).aemeasurable
      (f.continuous.comp pt_cont).aestronglyMeasurable).symm

/-! ### Polar coordinates in two ways -/

/-- The integrand `f(θ)` on the unit ball, as a function of `x₁` and the length `|x|`. -/
def ball (g : ℝ → ℝ≥0∞) (a r : ℝ) : ℝ≥0∞ := if r ≤ 1 then g (Real.arccos (a/r)) else 0

lemma ball_meas {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable fun p : ℝ × ℝ => ball g p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (hg.comp (Real.continuous_arccos.measurable.comp (measurable_fst.div measurable_snd)))
    measurable_const

/-- `∫₀¹ r³ dr = 1/4`. -/
lemma cube : (∫⁻ r in Ioi (0:ℝ), if r ≤ 1 then ENNReal.ofReal (r^3) else 0) = ENNReal.ofReal (1/4) := by
  have e : (fun r : ℝ => if r ≤ 1 then ENNReal.ofReal (r^3) else 0) =
      (Iic (1:ℝ)).indicator fun r => ENNReal.ofReal (r^3) := by
    funext r; simp [indicator]
  rw [e, setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num
  · exact (continuous_pow 3).integrableOn_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le 3

variable {g : ℝ → ℝ≥0∞}

/-- top.haar.su-two.proof, step 1. Polar coordinates in four dimensions. -/
theorem firstWay (hg : Measurable g) : (∫⁻ x : E4, ball g (x 0) ‖x‖) =
    ENNReal.ofReal (1/4) * ∫⁻ s, g (Real.arccos (s.1 0)) ∂σ := by
  have hm : Measurable fun x : E4 => ball g (x 0) ‖x‖ :=
    (ball_meas hg).comp ((by fun_prop : Measurable fun x : E4 => x 0).prodMk measurable_norm)
  rw [LebesgueMeasure.Polar.polar volume hm, ← cube, ← lintegral_mul_const _ (by
    exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h (s : S) : ball g ((r • s.1) 0) ‖r • s.1‖ = if r ≤ 1 then g (Real.arccos (s.1 0)) else 0 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp s.2, mul_one, Real.norm_of_nonneg (le_of_lt hr), ball,
      PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hr)]
  simp_rw [h, finrank_euclideanSpace_fin]
  split_ifs <;> simp

/-- The first coordinate and the other three. -/
lemma cut : ∃ F : E4 → ℝ × E3, MeasurePreserving F ∧ ∀ x, (F x).1 = x 0 ∧
    ‖x‖ = √((F x).1^2 + ‖(F x).2‖^2) := by
  refine ⟨fun x => (x 0, WithLp.toLp 2 fun i => x (Fin.succ i)), ?_, fun x => ⟨rfl, ?_⟩⟩
  · exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
        (PiLp.volume_preserving_ofLp (Fin 4)))
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

/-- top.haar.su-two.proof, step 1. Polar coordinates in three dimensions and in the plane. -/
theorem secondWay (hg : Measurable g) : (∫⁻ x : E4, ball g (x 0) ‖x‖) =
    ENNReal.ofReal π * ∫⁻ t in Ioo 0 π, ENNReal.ofReal (Real.sin t^2) * g t := by
  obtain ⟨F, hF, eF⟩ := cut
  let H := fun p : ℝ × ℝ => ball g p.1 √(p.1^2+p.2^2)
  have hH : Measurable H :=
    (ball_meas hg).comp (measurable_fst.prodMk (by fun_prop))
  have hK : Measurable fun p : ℝ × E3 => H (p.1, ‖p.2‖) := hH.comp (by fun_prop)
  let W := fun p : ℝ × ℝ => if 0 < p.2 then ENNReal.ofReal (p.2^2) * H p else 0
  have hW : Measurable W := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2^2)).mul hH) measurable_const
  -- three dimensions
  have three : (∫⁻ x : E4, ball g (x 0) ‖x‖) = ENNReal.ofReal (4*π) * ∫⁻ p, W p := by
    have e (x : E4) : ball g (x 0) ‖x‖ = H ((F x).1, ‖(F x).2‖) := by
      simp only [H]; rw [← (eF x).2, (eF x).1]
    simp_rw [e]
    rw [hF.lintegral_comp hK, volume_eq_prod, lintegral_prod _ hK.aemeasurable, volume_eq_prod,
      lintegral_prod _ hW.aemeasurable, ← lintegral_const_mul _ hW.lintegral_prod_right']
    congr 1; funext a
    rw [LebesgueMeasure.Polar.radial volume (f := fun s => H (a, s)) (hH.comp measurable_prodMk_left),
      finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
    congr 1
    · rw [ENNReal.ofReal_one, one_pow, one_mul, show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · rw [← lintegral_indicator measurableSet_Ioi]
      congr 1
  -- the plane
  have plane : (∫⁻ p, W p) = ENNReal.ofReal (1/4) *
      ∫⁻ t in Ioo 0 π, ENNReal.ofReal (Real.sin t^2) * g t := by
    have ha : Measurable fun r : ℝ => if r ≤ 1 then ENNReal.ofReal (r^3) else 0 :=
      Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
    have hb : Measurable fun t : ℝ => ENNReal.ofReal (Real.sin t^2) * g t :=
      (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (Real.sin t^2)).mul hg
    rw [← lintegral_comp_polarCoord_symm, polarCoord_target, volume_eq_prod, ← prod_restrict, ← cube,
      ← lintegral_indicator measurableSet_Ioo]
    have sub : (∫⁻ t, (Ioo 0 π).indicator (fun t => ENNReal.ofReal (Real.sin t^2) * g t) t) =
        ∫⁻ t in Ioo (-π) π, (Ioo 0 π).indicator (fun t => ENNReal.ofReal (Real.sin t^2) * g t) t := by
      rw [setLIntegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_left (by linarith [Real.pi_pos]))]
    rw [sub, ← lintegral_prod_mul ha.aemeasurable (hb.indicator measurableSet_Ioo).aemeasurable,
      prod_restrict]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    change 0 < r at hr
    change t ∈ Ioo (-π) π at ht
    have rad : √((r*Real.cos t)^2 + (r*Real.sin t)^2) = r := by
      rw [show (r*Real.cos t)^2 + (r*Real.sin t)^2 = r^2*(Real.sin t^2 + Real.cos t^2) by ring,
        Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hr.le]
    simp only [polarCoord_symm_apply, W, H, rad, smul_eq_mul]
    by_cases h : 0 < t
    · have hs := Real.sin_pos_of_pos_of_lt_pi h ht.2
      rw [ite_eq_left (mul_pos hr hs), indicator_of_mem (show t ∈ Ioo 0 π from ⟨h, ht.2⟩), ball,
        mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos h.le ht.2.le]
      split_ifs
      · rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
      · simp
    · have hs : Real.sin t ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h) ht.1.le
      rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hs)),
        indicator_of_notMem (fun k : t ∈ Ioo 0 π => h k.1), mul_zero, mul_zero]
  rw [three, plane, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- top.haar.su-two.proof, step 1. The image of the surface measure under `θ`. -/
theorem density : σ.map (fun s => Real.arccos (s.1 0)) =
    (volume.restrict (Ioo 0 π)).withDensity (fun t => ENNReal.ofReal (4*π*Real.sin t^2)) := by
  have hm : Measurable fun s : S => Real.arccos (s.1 0) := by
    apply Real.continuous_arccos.measurable.comp; fun_prop
  have hs : Measurable fun t : ℝ => ENNReal.ofReal (4*π*Real.sin t^2) := by fun_prop
  refine ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hm, lintegral_withDensity_eq_lintegral_mul _ hs hg]
  have e := (firstWay hg).symm.trans (secondWay hg)
  have q : ENNReal.ofReal 4 * ENNReal.ofReal (1/4) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [← one_mul (∫⁻ s, g (Real.arccos (s.1 0)) ∂σ), ← q, mul_assoc, e, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num), ← lintegral_const_mul _ (by fun_prop)]
  congr 1; funext t
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; rfl

lemma transfer (h : ℝ → ℂ) (hc : Continuous h) : (∫ s, h (Real.arccos (s.1 0)) ∂σ) =
    4*π * ∫ t in (0:ℝ)..π, h t * Real.sin t^2 := by
  have hm : Measurable fun s : S => Real.arccos (s.1 0) := by
    apply Real.continuous_arccos.measurable.comp; fun_prop
  rw [← integral_map (f := h) hm.aemeasurable hc.aestronglyMeasurable, density,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul, integral_Ioc_eq_integral_Ioo]
  congr 1; funext t
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast; ring

/-- The surface of the unit sphere in four dimensions, from the case `f = 1`. -/
lemma surface : σ.real univ = 2*π^2 := by
  have e := transfer (fun _ => 1) continuous_const
  have k : (∫ t in (0:ℝ)..π, (1:ℂ) * (Real.sin t:ℂ)^2) = ((π/2 : ℝ):ℂ) := by
    rw [← show (∫ t in (0:ℝ)..π, Real.sin t^2) = π/2 by simp [integral_sin_sq],
      ← intervalIntegral.integral_ofReal]
    congr 1; funext t; push_cast; ring
  rw [k, integral_const, Complex.real_smul, mul_one] at e
  have : σ.real univ = 4*π*(π/2) := by exact_mod_cast e
  rw [this]; ring

/-- top.haar.su-two (a), Weyl's formula, for every functional with the three properties of
the mean. -/
theorem weyl (J : Mean.Z G →ₗ[ℂ] ℂ) (hJ : Mean.Good J) (f : C(G, ℂ))
    (hf : ∀ u g : G, f (u * g * u⁻¹) = f g) :
    J f = 2/π * ∫ t in (0:ℝ)..π, f (diag t) * Real.sin t^2 := by
  have e (s : S) : f (pt s) = f (diag (Real.arccos (s.1 0))) := by
    obtain ⟨u, hu⟩ := conjugate (pt s)
    have h := hf u⁻¹ (pt s)
    rw [inv_inv, hu] at h
    exact h.symm
  rw [Shared.unique hJ sphereGood]
  change _ * ∫ s, f (pt s) ∂σ = _
  simp_rw [e]
  rw [transfer (fun t => f (diag t)) (f.continuous.comp diag_cont), surface]
  have : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  norm_num

end Arche.Lessons.Haar.SuTwoMean
