import Arche.Lessons.FourierPointwise.Kernel

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.Dini
open Shared Kernel

/-! Step 1: the difference as an integral. -/

lemma difference {f : ℝ → ℂ} (hf : Per f) (x : ℝ) (s : ℂ) (N : ℕ) :
    S f N x - s = ∫ t in (0:ℝ)..(1/2), phi f x s t * D N t := by
  have cD : Continuous fun t => (D N t : ℂ) := by fun_prop
  have half : (∫ t in (0:ℝ)..(1/2), 2 * s * (D N t : ℂ)) = s := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, D_half]
    push_cast; ring
  rw [formula hf]
  conv_lhs => rw [← half]
  rw [← intervalIntegral.integral_sub
    (((hf.right x _ _).add (hf.left x _ _)).mul_continuousOn cD.continuousOn)
    ((by fun_prop : Continuous fun t => 2 * s * (D N t : ℂ)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => by simp only [phi]; ring

/-! Step 2: divide by the sine. -/

lemma quotient_meas {f : ℝ → ℂ} (hf : Per f) (x : ℝ) (s : ℂ) (a b : ℝ) :
    AEStronglyMeasurable (fun t => phi f x s t / (Real.sin (π * t) : ℂ))
      (volume.restrict (Ioc a b)) := by
  have m : Measurable fun t : ℝ => ((Real.sin (π * t) : ℂ))⁻¹ :=
    (Complex.measurable_ofReal.comp (by fun_prop : Continuous fun t : ℝ => Real.sin (π*t)).measurable).inv
  simp only [div_eq_mul_inv]
  exact (hf.phi_int x s a b).1.aestronglyMeasurable.mul m.aestronglyMeasurable

/-- The kernel is the oscillation divided by the sine, so its integral over `(δ, 1/2)` tends to
zero when the quotient is integrable there. -/
lemma sineLimit {φ : ℝ → ℂ} {δ : ℝ} (h0 : 0 ≤ δ) (hd : δ < 1/2)
    (hi : IntegrableOn (fun t => φ t / (Real.sin (π * t) : ℂ)) (Ioc δ (1/2))) :
    Tendsto (fun N : ℕ => ∫ t in δ..(1/2), φ t * D N t) atTop (𝓝 0) := by
  set h := fun t => φ t / (Real.sin (π * t) : ℂ) with hh
  have osc := oscillation hd (hi.mono_set Ioo_subset_Ioc_self)
  have grow : Tendsto (fun N : ℕ => (2 * N + 1 : ℝ) / 2) atTop atTop := by
    apply Tendsto.atTop_div_const (by norm_num)
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have up : Tendsto (fun N : ℕ => (2 * N + 1 : ℝ) / 2) atTop far :=
    tendsto_comap_iff.mpr (tendsto_abs_atTop_atTop.comp grow)
  have down : Tendsto (fun N : ℕ => -((2 * N + 1 : ℝ) / 2)) atTop far :=
    tendsto_comap_iff.mpr (by simpa [Function.comp_def, abs_neg] using tendsto_abs_atTop_atTop.comp grow)
  have lim := ((osc.comp up).sub (osc.comp down)).mul_const (1 / (2 * Complex.I))
  rw [sub_zero, zero_mul] at lim
  refine lim.congr fun N => ?_
  have ih : IntervalIntegrable h volume δ (1/2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mpr hi
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_sub (ih.mul_continuousOn (by fun_prop))
    (ih.mul_continuousOn (by fun_prop)), ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hd.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have e : (Real.sin ((2*N+1)*π*t) : ℂ) =
      (Complex.exp (2 * π * Complex.I * (((2*N+1:ℝ)/2 : ℝ):ℂ) * t) -
        Complex.exp (2 * π * Complex.I * ((-((2*N+1:ℝ)/2) : ℝ):ℂ) * t)) * (1 / (2 * Complex.I)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have a : 2 * π * Complex.I * (((2*N+1:ℝ)/2 : ℝ):ℂ) * t = ((2*N+1)*π*t : ℝ) * Complex.I := by
      push_cast; ring
    have b : 2 * π * Complex.I * ((-((2*N+1:ℝ)/2) : ℝ):ℂ) * t = -((2*N+1)*π*t : ℝ) * Complex.I := by
      push_cast; ring
    rw [a, b]
    simp only [neg_mul]
    field_simp
    linear_combination (Complex.exp (-(((2*N+1)*π*t : ℝ) * Complex.I)) -
      Complex.exp (((2*N+1)*π*t : ℝ) * Complex.I)) * Complex.I_sq
  have pos : (Real.sin (π * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pos (h0.trans_lt ht.1) ht.2).ne'
  have k : (D N t : ℂ) = (Real.sin ((2*N+1)*π*t) : ℂ) / (Real.sin (π*t) : ℂ) := by
    rw [D_quot N (h0.trans_lt ht.1) ht.2]; push_cast; rfl
  rw [k, e, hh]
  field_simp

lemma limit {f : ℝ → ℂ} (hf : Per f) (x : ℝ) (s : ℂ)
    (h : IntegrableOn (fun t => ‖phi f x s t‖ / t) (Ioc 0 (1/2))) :
    Tendsto (fun N => S f N x) atTop (𝓝 s) := by
  have hi : IntegrableOn (fun t => phi f x s t / (Real.sin (π * t) : ℂ)) (Ioc 0 (1/2)) := by
    refine h.mono' (quotient_meas hf x s _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sin_pos ht.1 ht.2)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ht.1
      (by linarith [two_t_le ht.1.le ht.2, ht.1])
  have lim := sineLimit le_rfl (by norm_num) hi
  simp only [← difference hf] at lim
  simpa using lim.add_const s

/-! Step 3: the two special cases. -/

lemma special {f : ℝ → ℂ} (hf : Per f) (x : ℝ) (s : ℂ) {C α δ : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (h : ∀ t, 0 < t → t ≤ δ → ‖phi f x s t‖ ≤ 2 * C * t ^ α) :
    IntegrableOn (fun t => ‖phi f x s t‖ / t) (Ioc 0 (1/2)) := by
  let r := min δ (1/2)
  have r0 : 0 < r := lt_min hd (by norm_num)
  have r1 : r ≤ 1/2 := min_le_right _ _
  have meas (a b : ℝ) : AEStronglyMeasurable (fun t => ‖phi f x s t‖ / t) (volume.restrict (Ioc a b)) := by
    simp only [div_eq_mul_inv]
    exact (hf.phi_int x s a b).1.aestronglyMeasurable.norm.mul measurable_inv.aestronglyMeasurable
  rw [← Ioc_union_Ioc_eq_Ioc r0.le r1]
  refine IntegrableOn.union ?_ ?_
  · have p : IntegrableOn (fun t : ℝ => 2 * C * t ^ (α - 1)) (Ioc 0 r) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2*C)).1
    refine p.mono' (meas _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le),
      Real.rpow_sub_one ht.1.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h t ht.1 (ht.2.trans (min_le_left _ _))) ht.1.le
  · refine ((hf.phi_int x s r (1/2)).1.norm.div_const r).mono' (meas _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (r0.trans ht.1).le)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) r0 ht.1.le

lemma tends {u : ℝ → ℂ} {p : ℂ} {C α δ : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (h : ∀ t, 0 < t → t ≤ δ → ‖u t - p‖ ≤ C * t ^ α) : Tendsto u (𝓝[>] 0) (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun t : ℝ => C * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const ha.le).tendsto (0:ℝ)).const_mul C
    rw [Real.zero_rpow ha.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [Ioc_mem_nhdsGT hd] with t ht using h t ht.1 ht.2

lemma fromRight {f : ℝ → ℂ} {x : ℝ} {p : ℂ} :
    Tendsto (fun t => f (x + t)) (𝓝[>] 0) (𝓝 p) ↔ Tendsto f (𝓝[>] x) (𝓝 p) := by
  have h := (Homeomorph.addLeft x).isEmbedding.map_nhdsWithin_eq (Ioi 0) 0
  simp only [Homeomorph.coe_addLeft, image_const_add_Ioi, add_zero] at h
  rw [← h, tendsto_map'_iff]; rfl

lemma fromLeft {f : ℝ → ℂ} {x : ℝ} {p : ℂ} :
    Tendsto (fun t => f (x - t)) (𝓝[>] 0) (𝓝 p) ↔ Tendsto f (𝓝[<] x) (𝓝 p) := by
  have h := (Homeomorph.subLeft x).isEmbedding.map_nhdsWithin_eq (Ioi 0) 0
  simp only [Homeomorph.coe_subLeft, image_const_sub_Ioi, sub_zero] at h
  rw [← h, tendsto_map'_iff]; rfl

/-- ana.fourier-pointwise.dini.proof. Dini's condition, and its two special cases: a Hölder
condition at the point, and one-sided limits that are approached like a power. -/
theorem dini {f : ℝ → ℂ} (hf : Per f) (x : ℝ) :
    (∀ s : ℂ, IntegrableOn (fun t => ‖f (x + t) + f (x - t) - 2 * s‖ / t) (Ioc 0 (1/2)) →
      Tendsto (fun N => S f N x) atTop (𝓝 s)) ∧
    (∀ C α δ : ℝ, 0 < α → 0 < δ → (∀ t, |t| ≤ δ → ‖f (x + t) - f x‖ ≤ C * |t| ^ α) →
      Tendsto (fun N => S f N x) atTop (𝓝 (f x))) ∧
    (∀ (p m : ℂ) (C α δ : ℝ), 0 < α → 0 < δ →
      (∀ t, 0 < t → t ≤ δ → ‖f (x + t) - p‖ ≤ C * t ^ α ∧ ‖f (x - t) - m‖ ≤ C * t ^ α) →
      Tendsto f (𝓝[>] x) (𝓝 p) ∧ Tendsto f (𝓝[<] x) (𝓝 m) ∧
        Tendsto (fun N => S f N x) atTop (𝓝 ((p + m) / 2))) := by
  have two (p m : ℂ) (C α δ : ℝ) (ha : 0 < α) (hd : 0 < δ)
      (h : ∀ t, 0 < t → t ≤ δ → ‖f (x + t) - p‖ ≤ C * t ^ α ∧ ‖f (x - t) - m‖ ≤ C * t ^ α) :
      Tendsto (fun N => S f N x) atTop (𝓝 ((p + m) / 2)) := by
    refine limit hf x _ (special hf x _ (C := C) ha hd fun t h0 h1 => ?_)
    rw [show phi f x ((p+m)/2) t = (f (x+t) - p) + (f (x-t) - m) by unfold phi; ring]
    linarith [norm_add_le (f (x+t) - p) (f (x-t) - m), (h t h0 h1).1, (h t h0 h1).2]
  refine ⟨fun s h => limit hf x s h, fun C α δ ha hd h => ?_, fun p m C α δ ha hd h =>
    ⟨fromRight.mp (tends ha hd fun t h0 h1 => (h t h0 h1).1),
      fromLeft.mp (tends ha hd fun t h0 h1 => (h t h0 h1).2), two p m C α δ ha hd h⟩⟩
  have := two (f x) (f x) C α δ ha hd fun t h0 h1 =>
    ⟨by simpa [abs_of_pos h0] using h t (by rwa [abs_of_pos h0]),
      by simpa [abs_of_pos h0, sub_eq_add_neg] using h (-t) (by rwa [abs_neg, abs_of_pos h0])⟩
  simpa using this

end Arche.Lessons.FourierPointwise.Dini
