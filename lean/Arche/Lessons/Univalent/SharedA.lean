import Mathlib

/-! Integrals of squares of Laurent series over circles and rings. -/

open Set Metric Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Real ENNReal
noncomputable section
namespace Arche.Lessons.Univalent.SharedA

/-- Integrals of different powers over a circle vanish. -/
lemma turn (a : ℝ) (k : ℤ) :
    ∫ t in a..a+2*π, exp (k * t * I) = if k = 0 then 2 * (π:ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have ne : (k:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    have e : ∀ t : ℝ, exp (k * t * I) = exp (k * I * t) := fun t => by congr 1; ring
    simp_rw [e]
    rw [integral_exp_mul_complex ne]
    have : (k:ℂ) * I * ((a + 2*π : ℝ) : ℂ) = k * I * a + k * (2 * π * I) := by push_cast; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I]
    simp

variable {ι : Type*} [Countable ι] {A : ι → ℂ} {p : ι → ℤ}

lemma termwise {f : ι → ℝ → ℂ} {G : ℝ → ℂ} {B : ι → ℝ} {a b : ℝ}
    (cont : ∀ k, Continuous (f k)) (hb : ∀ k t, ‖f k t‖ ≤ B k) (sB : Summable B)
    (h : ∀ t, HasSum (fun k => f k t) (G t)) :
    HasSum (fun k => ∫ t in a..b, f k t) (∫ t in a..b, G t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => B k)
    (fun k => (cont k).aestronglyMeasurable) (fun k => .of_forall fun t _ => hb k t)
    (.of_forall fun _ _ => sB) intervalIntegrable_const (.of_forall fun t _ => h t)

lemma wave_norm (k : ℤ) (t : ℝ) : ‖exp (k * t * I)‖ = 1 := by
  have : (k:ℂ) * t * I = ((k * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

/-- A coefficient of a trigonometric series as an integral. -/
lemma extract {F : ℝ → ℂ} (inj : Function.Injective p) (hs : Summable fun k => ‖A k‖)
    (H : ∀ t : ℝ, HasSum (fun k => A k * exp (p k * t * I)) (F t)) (a : ℝ) (j : ι) :
    ∫ t in a..a+2*π, F t * exp (-(p j * t * I)) = 2 * π * A j := by
  classical
  have T := termwise (a := a) (b := a+2*π)
    (f := fun k t => A k * exp (p k * t * I) * exp (-(p j * t * I)))
    (G := fun t => F t * exp (-(p j * t * I))) (B := fun k => ‖A k‖)
    (fun k => by fun_prop) (fun k t => by
      have := wave_norm (-p j) t
      push_cast at this
      rw [neg_mul, neg_mul] at this
      simp [wave_norm, this]) hs (fun t => (H t).mul_right _)
  have e (k : ι) : ∫ t in a..a+2*π, A k * exp (p k * t * I) * exp (-(p j * t * I)) =
      if k = j then 2 * π * A j else 0 := by
    have : ∀ t : ℝ, A k * exp (p k * t * I) * exp (-(p j * t * I)) =
        A k * exp (((p k - p j : ℤ) : ℂ) * t * I) := fun t => by
      rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, turn]
    by_cases h : k = j
    · simp [h, mul_comm]
    · simp [h, sub_eq_zero, inj.eq_iff]
  simp_rw [e] at T
  refine T.unique ?_
  simpa using hasSum_ite_eq j (2 * π * A j)

omit [Countable ι] in
lemma series_continuous {F : ℝ → ℂ} (hs : Summable fun k => ‖A k‖)
    (H : ∀ t : ℝ, HasSum (fun k => A k * exp (p k * t * I)) (F t)) : Continuous F := by
  have : F = fun t : ℝ => ∑' k, A k * exp (p k * t * I) := funext fun t => (H t).tsum_eq.symm
  rw [this]
  exact continuous_tsum (fun k => by fun_prop) hs fun k t => by simp [wave_norm]

/-- The mean of the square of an absolutely convergent trigonometric series. -/
lemma parseval {F : ℝ → ℂ} (inj : Function.Injective p) (hs : Summable fun k => ‖A k‖)
    (H : ∀ t : ℝ, HasSum (fun k => A k * exp (p k * t * I)) (F t)) (a : ℝ) :
    HasSum (fun k => 2 * π * ‖A k‖^2) (∫ t in a..a+2*π, ‖F t‖^2) := by
  have cF := series_continuous hs H
  have bF (t : ℝ) : ‖F t‖ ≤ ∑' k, ‖A k‖ := by
    rw [← (H t).tsum_eq]
    exact tsum_of_norm_bounded hs.hasSum fun k => by simp [wave_norm]
  have T := termwise (a := a) (b := a+2*π)
    (f := fun k t => A k * exp (p k * t * I) * conj (F t))
    (G := fun t => F t * conj (F t)) (B := fun k => ‖A k‖ * ∑' k, ‖A k‖)
    (fun k => (by fun_prop : Continuous fun t : ℝ => A k * exp (p k * t * I)).mul
      (continuous_conj.comp cF)) (fun k t => by
      simp only [norm_mul, wave_norm, mul_one, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (bF t) (norm_nonneg _))
    (hs.mul_right _) (fun t => (H t).mul_right _)
  have e (k : ι) : ∫ t in a..a+2*π, A k * exp (p k * t * I) * conj (F t) =
      ((2 * π * ‖A k‖^2 : ℝ) : ℂ) := by
    have : ∀ t : ℝ, A k * exp (p k * t * I) * conj (F t) =
        A k * conj (F t * exp (-(p k * t * I))) := fun t => by
      rw [map_mul, ← exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal, map_intCast]
      ring_nf
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.intervalIntegral_conj, extract inj hs H]
    have := Complex.mul_conj (A k)
    rw [Complex.normSq_eq_norm_sq] at this
    simp only [map_mul, conj_ofReal, map_ofNat]
    push_cast at this ⊢
    linear_combination 2 * π * this
  simp_rw [e] at T
  have e2 : ∫ t in a..a+2*π, F t * conj (F t) = ((∫ t in a..a+2*π, ‖F t‖^2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e2] at T
  exact_mod_cast T

/-- The area formula for an injective holomorphic map: its real Jacobian determinant
is the square of the absolute value of the derivative. -/
lemma area_formula {f : ℂ → ℂ} {s : Set ℂ} (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : MeasurableSet s) (inj : InjOn f s) :
    volume (f '' s) = ∫⁻ z in s, ‖deriv f z‖ₑ^2 := by
  have det (c : ℂ) : LinearMap.det ((((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ :
      ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) = ‖c‖^2 := by
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two, ← normSq_eq_norm_sq, normSq_apply]
    simp [LinearMap.toMatrix_apply]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) inj]
  refine lintegral_congr fun z => ?_
  rw [ContinuousLinearMap.det, det, abs_of_nonneg (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The open ring. -/
def ring (s r : ℝ) : Set ℂ := {z | s < ‖z‖ ∧ ‖z‖ < r}

lemma ring_open (s r : ℝ) : IsOpen (ring s r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Polar coordinates on a ring. -/
lemma polar {s r : ℝ} (hs : 0 ≤ s) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in ring s r, f z = ∫⁻ ρ in Ioo s r, ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal ρ * f (ρ * exp (t * I)) := by
  have form (q : ℝ × ℝ) : Complex.polarCoord.symm q = q.1 * exp (q.2 * I) := by
    rw [Complex.polarCoord_symm_apply, exp_mul_I]; simp
  rw [← lintegral_indicator (ring_open s r).measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have target : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  have m1 : MeasurableSet (Ioo s r ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  have meas : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal q.1 * f (q.1 * exp (q.2 * I)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp (by fun_prop))
  rw [← setLIntegral_prod (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * f (q.1 * exp (q.2 * I)))
    meas.aemeasurable, ← Measure.volume_eq_prod, target,
    ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), ← lintegral_indicator m1]
  refine lintegral_congr fun q => ?_
  obtain ⟨ρ, t⟩ := q
  by_cases h : (ρ, t) ∈ Ioo s r ×ˢ Ioo (-π) π
  · have pos : 0 < ρ := hs.trans_lt h.1.1
    have mem : (ρ : ℂ) * exp (t * I) ∈ ring s r := by
      simpa [ring, norm_exp_ofReal_mul_I, abs_of_pos pos] using h.1
    rw [indicator_of_mem h, indicator_of_mem (show (ρ,t) ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π from ⟨pos, h.2⟩),
      form, indicator_of_mem mem, smul_eq_mul]
  · rw [indicator_of_notMem h]
    by_cases h' : (ρ, t) ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π
    · have pos : 0 < ρ := h'.1
      have mem : (ρ : ℂ) * exp (t * I) ∉ ring s r := fun m => h ⟨by
        simpa [ring, norm_exp_ofReal_mul_I, abs_of_pos pos] using m, h'.2⟩
      rw [indicator_of_mem h', form, indicator_of_notMem mem, smul_zero]
    · rw [indicator_of_notMem h']

/-- The integral of the square of a Laurent series over a ring. -/
lemma ring_integral {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) {F : ℂ → ℂ} (mF : Measurable F)
    (inj : Function.Injective p) (ne : ∀ k, p k ≠ -1)
    (H : ∀ z ∈ ring s r, HasSum (fun k => A k * z^(p k)) (F z)) :
    ∫⁻ z in ring s r, ‖F z‖ₑ^2 =
      ∑' k, ENNReal.ofReal (π * ‖A k‖^2 * (r^(2*(p k+1)) - s^(2*(p k+1))) / (p k + 1)) := by
  rw [polar hs.le (mF.eNorm.pow_const 2)]
  have inner : ∀ ρ ∈ Ioo s r, ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal ρ * ‖F (ρ * exp (t * I))‖ₑ^2 =
      ∑' k, ENNReal.ofReal (2 * π * ‖A k‖^2 * ρ^(2*p k+1)) := by
    intro ρ hρ
    have pos : 0 < ρ := hs.trans hρ.1
    have ρ0 : (ρ:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have H' : ∀ t : ℝ, HasSum (fun k => (A k * (ρ:ℂ)^(p k)) * exp (p k * t * I))
        (F (ρ * exp (t * I))) := by
      intro t
      refine (H _ (show _ ∈ ring s r by
        simpa [ring, norm_exp_ofReal_mul_I, abs_of_pos pos] using hρ)).congr_fun fun k => ?_
      rw [mul_zpow, ← exp_intCast_mul]
      ring_nf
    have sm : Summable fun k => ‖A k * (ρ:ℂ)^(p k)‖ := by
      have := (H' 0).summable.norm
      simpa using this
    have P := parseval inj sm H' (-π)
    have c := (series_continuous sm H').norm.pow 2
    rw [show -π + 2*π = π by ring] at P
    have e : ∫⁻ t in Ioo (-π) π, ‖F (ρ * exp (t * I))‖ₑ^2 =
        ENNReal.ofReal (∫ t in (-π)..π, ‖F (ρ * exp (t * I))‖^2) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun t => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · exact (c.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      · exact .of_forall fun t => by positivity
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e, ← ENNReal.ofReal_mul pos.le,
      ← P.tsum_eq, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (P.summable.mul_left ρ)]
    refine tsum_congr fun k => ?_
    congr 1
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg pos.le, mul_pow,
      zpow_add₀ pos.ne', zpow_one, show ρ^(2 * p k) = (ρ^(p k))^2 by
        rw [mul_comm, zpow_mul]; norm_cast]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo inner, lintegral_tsum fun k => by fun_prop]
  refine tsum_congr fun k => ?_
  have zero : (0:ℝ) ∉ uIcc s r := by
    rw [uIcc_of_le hsr]; exact fun h => absurd h.1 (not_le.mpr hs)
  have ci : ContinuousOn (fun ρ : ℝ => 2 * π * ‖A k‖^2 * ρ^(2*p k+1)) (Icc s r) :=
    continuousOn_const.mul (continuousOn_id.zpow₀ _ fun x hx => .inl (hs.trans_le hx.1).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsr,
      intervalIntegral.integral_const_mul, integral_zpow (.inr ⟨by have := ne k; omega, zero⟩)]
    have : (p k : ℝ) + 1 ≠ 0 := by
      have := ne k
      exact_mod_cast (show p k + 1 ≠ 0 by omega)
    rw [show 2 * p k + 1 + 1 = 2 * (p k + 1) by ring]
    push_cast
    rw [show (2:ℝ) * p k + 1 + 1 = 2 * (p k + 1) by ring]
    field_simp
  · exact (ci.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have : 0 < ρ := hs.trans hρ.1
    positivity

end Arche.Lessons.Univalent.SharedA
