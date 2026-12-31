import Arche.Lessons.Astra.GeoEight1.Paths

open Complex Set MeasureTheory GaussianFourier
open scoped Real RealInnerProductSpace Topology
open Arche.Lessons.Astra.GeoEight1.Shared Arche.Lessons.Astra.GeoEight1.Paths
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Gaussian

def osc (y x : E 8) := cexp (-(2 * π * I) * (⟪y,x⟫ : ℂ))

lemma osc_norm (y x : E 8) : ‖osc y x‖ = 1 := by
  have he : -(2 * π * I) * (⟪y,x⟫ : ℂ) = ((-(2*π) * ⟪y,x⟫ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [osc, he, norm_exp_ofReal_mul_I]

lemma abs_ker (z : ℂ) (x : E 8) :
    ‖ker (Paths.sq x) z‖ = Real.exp (-(π * z.im) * ‖x‖ ^ 2) := by
  rw [ker, norm_exp, Paths.sq, ← ofReal_pow]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring_nf

lemma integrable_ker {z : ℂ} (hz : 0 < z.im) :
    Integrable fun x : E 8 => ker (Paths.sq x) z := by
  have hb : 0 < (-(π * I * z)).re := by simp; positivity
  convert integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb 0 (0 : E 8) using 1
  funext x
  rw [ker, Paths.sq]
  congr 1
  ring

lemma integral_norm {z : ℂ} (hz : 0 < z.im) :
    ∫ x : E 8, ‖ker (Paths.sq x) z‖ = (z.im ^ 4)⁻¹ := by
  simp_rw [abs_ker]
  rw [integral_rexp_neg_mul_sq_norm (by positivity)]
  have he : (Module.finrank ℝ (E 8) : ℝ) / 2 = ↑(4 : ℕ) := by norm_num [E]
  rw [he, Real.rpow_natCast, ← div_div, div_self Real.pi_ne_zero,
    one_div, inv_pow]

lemma axis_ker (t : ℝ) (x y : E 8) : osc y x * ker (Paths.sq x) (I * t) =
    cexp (-(π * t) * (‖x‖ : ℂ)^2 + (-(2 * π * I)) * (⟪y,x⟫ : ℂ)) := by
  rw [osc, ker, ← Complex.exp_add, Paths.sq]
  congr 1
  linear_combination ((π : ℂ) * t * (‖x‖ : ℂ)^2) * I_sq

lemma axis_factor (t : ℝ) :
    ((π : ℂ) / (π * t)) ^ ((Fintype.card (Fin 8) : ℂ) / 2) = ((I * t)^4)⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : (Fintype.card (Fin 8) : ℂ) / 2 = ↑(4 : ℕ) := by norm_num
  have hi : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num
  rw [he, cpow_natCast, ← div_div, div_self hπ, one_div, inv_pow, mul_pow I, hi, one_mul]

lemma axis_exp {t : ℝ} (ht : 0 < t) (y : E 8) :
    cexp ((-(2 * π * I))^2 * (‖y‖ : ℂ)^2 / (4 * (π * t))) =
    ker (Paths.sq y) (invS (I * t)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [ker, Paths.sq, invS]
  congr 1
  simp only [neg_sq, mul_pow, I_sq]
  field_simp
  ring

lemma axis {t : ℝ} (ht : 0 < t) (y : E 8) :
    transform (fun x => ker (Paths.sq x) (I * t)) y =
      ((I * t)^4)⁻¹ * ker (Paths.sq y) (invS (I * t)) := by
  have hb : 0 < (π * (t : ℂ)).re := by simp; positivity
  change (∫ x, osc y x * ker (Paths.sq x) (I * t)) = _
  simp_rw [axis_ker]
  rw [integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb (-(2 * π * I)) y,
    axis_factor, axis_exp ht]

lemma gaussian_diff (y : E 8) :
    DifferentiableOn ℂ (fun z => transform (fun x => ker (Paths.sq x) z) y) H := by
  intro z hz
  change 0 < z.im at hz
  let a := z.im / 4
  have ha : 0 < a := by unfold a; positivity
  let G (u : ℂ) (x : E 8) := osc y x * ker (Paths.sq x) u
  let G' (u : ℂ) (x : E 8) := osc y x * (ker (Paths.sq x) u * (π * I * Paths.sq x))
  have hh : {u : ℂ | 2 * a < u.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_im).mem_nhds (show 2 * a < z.im by unfold a; linarith)
  have hc (u : ℂ) : Continuous (G u) := by unfold G osc ker Paths.sq; fun_prop
  have hg : Integrable (G z) := by
    refine (integrable_ker hz).norm.mono' (hc _).aestronglyMeasurable ?_
    filter_upwards with x
    simp [G, osc_norm]
  have hc' : Continuous (G' z) := by unfold G' osc ker Paths.sq; fun_prop
  have hai : 0 < (I * a).im := by simpa
  have b := (integrable_ker hai).norm.div_const a
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') hh
    (Filter.Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
    hg hc'.aestronglyMeasurable ?_ b ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards with x
    intro u hu
    change 2 * a < u.im at hu
    simp only [G', norm_mul, osc_norm, one_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Paths.sq, norm_pow,
      Real.norm_of_nonneg (norm_nonneg _)]
    rw [← Paths.sq, abs_ker, abs_ker, I_mul_im, ofReal_re, le_div_iff₀ ha, mul_assoc]
    have h := Real.add_one_le_exp (π * ‖x‖ ^ 2 * a)
    refine (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one) h)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ‖x‖)) (sub_nonneg.mpr hu.le)]
  · filter_upwards with x
    intro u _
    simpa [G', G, ker] using
      (((hasDerivAt_id' u).const_mul ((π : ℂ) * I * Paths.sq x)).cexp.const_mul (osc y x))

lemma gaussian {z : ℂ} (hz : 0 < z.im) (y : E 8) :
    transform (fun x => ker (Paths.sq x) z) y = (z^4)⁻¹ * ker (Paths.sq y) (invS z) := by
  have ho : IsOpen H := isOpen_lt continuous_const continuous_im
  have hr : DifferentiableOn ℂ (fun u : ℂ => (u^4)⁻¹ * ker (Paths.sq y) (invS u)) H := by
    intro u hu
    have hu' : u ≠ 0 := by intro e; simp [H, e] at hu
    unfold ker invS
    fun_prop (disch := simp [hu'])
  refine ((gaussian_diff y).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hr.analyticOnNhd ho) (convex_halfSpace_im_gt 0).isPreconnected
    (show I ∈ H by simp [H]) ?_ hz
  have ht : Filter.Tendsto (fun t : ℝ => I * t) (𝓝[>] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Continuous (fun t : ℝ => I * t) by fun_prop).continuousWithinAt
        (x := 1) (s := Ioi 1) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      simp [ht.ne']
  intro hn
  obtain ⟨t, hlt, hne⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)) (a := 1)) (ht.eventually hn)).exists
  exact hne (axis (lt_trans zero_lt_one hlt) y)

lemma swap (S : Set ℝ) (z w : ℝ → ℂ) (hS : MeasurableSet S)
    (hz : ContinuousOn z S) (hw : ContinuousOn w S) (hp : ∀ t ∈ S, 0 < (z t).im)
    (hwi : IntegrableOn (fun t => ‖w t‖ / (z t).im ^ 4) S) (y : E 8) :
    Integrable (fun x : E 8 => ∫ t in S, w t * ker (Paths.sq x) (z t)) ∧
    transform (fun x => ∫ t in S, w t * ker (Paths.sq x) (z t)) y =
      ∫ t in S, w t * ((z t)^4)⁻¹ * ker (Paths.sq y) (invS (z t)) := by
  let G (p : ℝ × E 8) := w p.1 * ker (Paths.sq p.2) (z p.1)
  have hc : ContinuousOn G (S ×ˢ univ) := by
    have hm : MapsTo (fun p : ℝ × E 8 => p.1) (S ×ˢ univ) S := fun _ h => h.1
    have hs : Continuous (fun p : ℝ × E 8 => (π : ℂ) * I * (‖p.2‖ : ℂ)^2) :=
      continuous_const.mul ((continuous_ofReal.comp continuous_snd.norm).pow 2)
    have he := hs.continuousOn.mul (hz.comp continuous_fst.continuousOn hm)
    exact (hw.comp continuous_fst.continuousOn hm).mul he.cexp
  have hm : AEStronglyMeasurable G ((volume.restrict S).prod volume) := by
    have e : (volume.restrict S).prod (volume : Measure (E 8)) =
        (volume.prod volume).restrict (S ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    exact hc.aestronglyMeasurable (hS.prod MeasurableSet.univ)
  have hi : Integrable G ((volume.restrict S).prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hS] with t ht
      exact (integrable_ker (hp t ht)).const_mul (w t)
    · apply Integrable.congr hwi
      filter_upwards [ae_restrict_mem hS] with t ht
      simp only [G, norm_mul, integral_const_mul, integral_norm (hp t ht), div_eq_mul_inv]
  refine ⟨hi.integral_prod_right, ?_⟩
  have hosc : Integrable (Function.uncurry fun t x => osc y x * G (t, x))
      ((volume.restrict S).prod volume) := by
    have hcont : Continuous (fun p : ℝ × E 8 => osc y p.2) := by unfold osc; fun_prop
    refine hi.norm.mono' (hcont.aestronglyMeasurable.mul hm) ?_
    filter_upwards with p
    simp [Function.uncurry, osc_norm]
  calc
    _ = ∫ x, ∫ t in S, osc y x * G (t,x) := by
      simp_rw [integral_const_mul]
      rfl
    _ = ∫ t in S, ∫ x, osc y x * G (t,x) := (integral_integral_swap hosc).symm
    _ = _ := by
      refine setIntegral_congr_fun hS fun t ht => ?_
      simp only [G, mul_left_comm (osc y _) (w t), integral_const_mul]
      rw [mul_assoc, ← gaussian (hp t ht)]
      rfl

end Arche.Lessons.Astra.GeoEight1.Gaussian
