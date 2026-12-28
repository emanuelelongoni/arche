import Arche.Lessons.Astra.GeoEight1.Paths

set_option autoImplicit false
noncomputable section

open Complex Set MeasureTheory
namespace Arche.Lessons.Astra.GeoEight1.Estimates
open Shared Paths

variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ}

@[simp] lemma seg_im (b t : ℝ) : (seg b t).im = t := by simp [seg]
@[simp] lemma ray_im (t : ℝ) : (ray t).im = t := by simp [ray]

lemma ker_norm (x : E 8) (z : ℂ) :
    ‖ker (sq x) z‖ = Real.exp (-Real.pi * ‖x‖^2 * z.im) := by
  rw [Paths.ker, Paths.sq, norm_exp]
  congr 1
  simp [mul_re, mul_im, pow_two]

lemma cont_weight (d : Data ε ρ C) (b : ℝ) : ContinuousOn (weight ε ρ b) U := by
  let z (t : ℝ) := seg b t - b
  have hc : Continuous z := by unfold z seg; fun_prop
  have hi (t : ℝ) : (z t).im = t := by simp [z]
  have hn (t) (ht : t ∈ U) : z t ≠ 0 := by
    intro h
    have := hi t
    rw [h,zero_im] at this
    exact ht.1.ne this
  have hg : ContinuousOn (fun t => ρ (invS (z t))) U := by
    apply d.hol.continuousOn.comp (f := fun t => invS (z t))
    · change ContinuousOn (fun t => (-1:ℂ) / z t) U
      exact (continuousOn_const (c := (-1:ℂ))).div hc.continuousOn hn
    · intro t ht
      change 0 < (invS (z t)).im
      rw [invS, neg_div, one_div, neg_im, inv_im, neg_div, neg_neg, hi]
      exact div_pos ht.1 (normSq_pos.mpr (hn t ht))
  exact continuousOn_const.mul ((continuousOn_const.mul (hc.continuousOn.pow 2)).mul hg)

lemma cont_tail (d : Data ε ρ C) : ContinuousOn (tail ρ) T := by
  apply continuousOn_const.mul
  apply d.hol.continuousOn.comp (f := ray)
  · unfold ray; fun_prop
  · intro t ht
    change 0 < (ray t).im
    rw [ray_im]
    exact zero_lt_one.trans ht

/-- The factor dt in the parameterization contributes a bounded extra norm. -/
lemma weight_est (d : Data ε ρ C) (b : ℝ) (hb : |b| ≤ 1) (t : ℝ) (ht : t ∈ U) :
    ‖weight ε ρ b t‖ ≤ 4 * C * t^2 * Real.exp (-(Real.pi / (2*t))) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hb' : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  let z := seg b t - b
  have hi : z.im = t := by simp [z]
  have hp : 0 < normSq z := normSq_pos.mpr (fun h => ht0.ne (by rw [← hi,h,zero_im]))
  have hsq : normSq z ≤ 2*t^2 := by
    have hr : z.re = -b*t := by simp [z,seg]
    rw [normSq_apply,hr,hi]
    nlinarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg t)]
  have he : 1 / (2*t) ≤ (invS z).im := by
    rw [invS, neg_div, one_div z, neg_im, inv_im, neg_div, neg_neg, hi]
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith
  have hhalf : 1 / 2 ≤ 1 / (2*t) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have he' : ‖ρ (invS z)‖ ≤ C * Real.exp (-(Real.pi / (2*t))) := by
    apply (d.bound _ (hhalf.trans he)).trans
    apply mul_le_mul_of_nonneg_left _ d.nonneg
    apply Real.exp_le_exp.mpr
    convert mul_le_mul_of_nonpos_left he (neg_nonpos.mpr Real.pi_pos.le) using 1
    ring
  have h1 : ‖I - b‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_I, norm_real, Real.norm_eq_abs]
    linarith
  have h2 : ‖ε‖ = 1 := by rcases d.sign with h|h <;> simp [h]
  change ‖(I - b) * (ε * z^2 * ρ (invS z))‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_pow, h2, one_mul, Complex.sq_norm]
  calc
    _ ≤ 2 * (2*t^2 * (C * Real.exp (-(Real.pi / (2*t))))) := by
      have := d.nonneg
      gcongr
    _ = _ := by ring

/-- Two powers of t from the exponential absorb the Fourier Jacobian. -/
lemma exp_est (t : ℝ) (ht : 0 < t) :
    Real.exp (-(Real.pi / (2*t))) ≤ 4 * t^2 := by
  have h : 1 ≤ Real.exp (Real.pi / (4*t)) * (2*t) := by
    have hl := Real.add_one_le_exp (Real.pi / (4*t))
    have hi := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*t)
    field_simp at hi
    linarith [Real.pi_gt_three]
  rw [show -(Real.pi / (2*t)) = -(Real.pi / (4*t) + Real.pi / (4*t)) by ring,
    Real.exp_neg, Real.exp_add, inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [one_le_pow₀ h (n := 2)]

lemma weighted (d : Data ε ρ C) (b : ℝ) (hb : |b| ≤ 1) :
    IntegrableOn (fun t => ‖weight ε ρ b t‖ / (seg b t).im ^ 4) U := by
  simp only [seg_im]
  have hc : ContinuousOn (fun t => ‖weight ε ρ b t‖ / t ^ 4) U :=
    (cont_weight d b).norm.div (continuousOn_id.pow 4) (fun _ ht => pow_ne_zero _ ht.1.ne')
  have h : IntegrableOn (fun _ : ℝ => 16 * C) U :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply Integrable.mono' h (hc.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have := d.nonneg
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := weight_est d b hb t ht
    _ ≤ 4 * C * t^2 * (4 * t^2) := mul_le_mul_of_nonneg_left (exp_est t ht0) (by positivity)
    _ = _ := by ring

lemma bare (d : Data ε ρ C) (b : ℝ) (hb : |b| ≤ 1) : IntegrableOn (weight ε ρ b) U := by
  apply Integrable.mono' (weighted d b hb)
    ((cont_weight d b).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [seg_im, le_div_iff₀ (pow_pos ht.1 _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)

lemma tail_est (d : Data ε ρ C) (t : ℝ) (ht : t ∈ T) :
    ‖tail ρ t‖ ≤ C * Real.exp (-Real.pi * t) := by
  rw [tail, norm_mul, norm_I,one_mul]
  have h : 1 < t := ht
  simpa only [ray_im] using d.bound (ray t) (by rw [ray_im]; linarith)

lemma bare_tail (d : Data ε ρ C) : IntegrableOn (tail ρ) T := by
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) 1).const_mul C)
    ((cont_tail d).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact tail_est d t ht

lemma weighted_tail (d : Data ε ρ C) :
    IntegrableOn (fun t => ‖tail ρ t‖ / (ray t).im ^ 4) T := by
  simp only [ray_im]
  have hc : ContinuousOn (fun t => ‖tail ρ t‖ / t ^ 4) T :=
    (cont_tail d).norm.div (continuousOn_id.pow 4)
      (fun _ ht => pow_ne_zero _ (zero_lt_one.trans ht).ne')
  apply Integrable.mono' (bare_tail d).norm (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (le_of_lt ht))

lemma with_kernel {w z : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hz : Continuous z) (hi : ∀ t ∈ s, 0 ≤ (z t).im) (hw : IntegrableOn w s) :
    (∀ x : E 8, IntegrableOn (fun t => w t * ker (sq x) (z t)) s) ∧
    Continuous (fun x : E 8 => ∫ t in s, w t * ker (sq x) (z t)) := by
  have hm (x : E 8) : AEStronglyMeasurable (fun t => w t * ker (sq x) (z t))
      (volume.restrict s) := by
    have hc : Continuous (fun t => ker (sq x) (z t)) := by unfold Paths.ker; fun_prop
    exact hw.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hb (x : E 8) : ∀ᵐ t ∂volume.restrict s, ‖w t * ker (sq x) (z t)‖ ≤ ‖w t‖ := by
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_mul,ker_norm]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul, neg_mul]
    have := hi t ht
    exact neg_nonpos.mpr (by positivity)
  refine ⟨fun x => Integrable.mono' hw.norm (hm x) (hb x), ?_⟩
  apply continuous_of_dominated hm hb hw.norm
  exact Filter.Eventually.of_forall fun _ => by unfold Paths.ker Paths.sq; fun_prop

lemma balance (r t : ℝ) (ht : 0 < t) :
    Real.sqrt 2 * r ≤ 1 / (2*t) + r^2*t := by
  have h := sq_nonneg (Real.sqrt 2 * (r*t) - 1)
  rw [sub_sq, mul_pow, Real.sq_sqrt (by norm_num)] at h
  field_simp
  nlinarith

def decay (x : E 8) := Real.exp (-Real.sqrt 2 * Real.pi * ‖x‖)

lemma piece_bound (d : Data ε ρ C) (b : ℝ) (hb : |b| ≤ 1) (x : E 8) :
    ‖piece ε ρ b (sq x)‖ ≤ 4 * C * decay x := by
  have hv : volume.real U = 1 := by rw [U, Real.volume_real_Ioc]; norm_num
  conv_rhs => rw [← mul_one (4 * C * decay x), ← hv]
  apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
  intro t ht
  have ht0 : 0 < t := ht.1
  have hc := d.nonneg
  rw [norm_mul,ker_norm,seg_im]
  calc
    _ ≤ 4 * C * t^2 * Real.exp (-(Real.pi / (2*t))) * Real.exp (-Real.pi * ‖x‖^2 * t) :=
      mul_le_mul_of_nonneg_right (weight_est d b hb t ht) (Real.exp_pos _).le
    _ = 4 * C * t^2 * Real.exp (-Real.pi * (1/(2*t) + ‖x‖^2*t)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 4 * C * decay x := by
      apply mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1.le ht.2)) _
        (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      convert mul_le_mul_of_nonpos_left (balance ‖x‖ t ht0)
        (neg_nonpos.mpr Real.pi_pos.le) using 1
      ring

lemma last_bound (d : Data ε ρ C) (x : E 8) :
    ‖last ρ (sq x)‖ ≤ C * decay x := by
  let a := Real.pi * (1 + ‖x‖^2)
  have ha : 1 ≤ a := by
    have := Real.pi_gt_three
    unfold a
    nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖x‖)]
  have hp := zero_lt_one.trans_le ha
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 1).const_mul C
  have hc := d.nonneg
  refine le_trans (norm_integral_le_of_norm_le hi ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,ker_norm,ray_im]
    apply (mul_le_mul_of_nonneg_right (tail_est d t ht) (Real.exp_pos _).le).trans
    rw [mul_assoc, ← Real.exp_add]
    apply le_of_eq
    unfold a
    congr 2
    ring
  · rw [T, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hp),mul_one,neg_div_neg_eq]
    apply mul_le_mul_of_nonneg_left _ hc
    apply (div_le_self (Real.exp_pos _).le ha).trans
    apply Real.exp_le_exp.mpr
    have e : Real.sqrt 2 * ‖x‖ ≤ 1 + ‖x‖^2 := by
      linarith [balance ‖x‖ 1 one_pos]
    unfold a
    linarith [mul_le_mul_of_nonneg_left e Real.pi_pos.le]

lemma function_bound (d : Data ε ρ C) (x : E 8) :
    ‖function ε ρ x‖ ≤ 18 * C * decay x := by
  rw [function,h,norm_mul,norm_I,one_mul]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  linarith [piece_bound d (-1) (by norm_num) x, piece_bound d 1 (by norm_num) x,
    piece_bound d 0 (by norm_num) x, last_bound d x]

theorem certificate (d : Data ε ρ C) :
    (∀ b : ℝ, |b| ≤ 1 → ContinuousOn (weight ε ρ b) U ∧
      IntegrableOn (fun t => ‖weight ε ρ b t‖ / (seg b t).im ^ 4) U ∧
      ∀ x : E 8, IntegrableOn (fun t => weight ε ρ b t * ker (sq x) (seg b t)) U) ∧
    (ContinuousOn (tail ρ) T ∧
      IntegrableOn (fun t => ‖tail ρ t‖ / (ray t).im ^ 4) T ∧
      ∀ x : E 8, IntegrableOn (fun t => tail ρ t * ker (sq x) (ray t)) T) ∧
    Continuous (function ε ρ) ∧
    ∃ D : ℝ, ∀ x, ‖function ε ρ x‖ ≤ D * Real.exp (-Real.sqrt 2 * Real.pi * ‖x‖) := by
  have p (b : ℝ) (hb : |b| ≤ 1) := with_kernel (z := seg b) measurableSet_Ioc
    (by unfold seg; fun_prop) (fun t ht => by rw [seg_im]; exact ht.1.le) (bare d b hb)
  have l := with_kernel (z := ray) measurableSet_Ioi (by unfold ray; fun_prop)
    (fun t ht => by rw [ray_im]; exact zero_le_one.trans (le_of_lt ht)) (bare_tail d)
  refine ⟨fun b hb => ⟨cont_weight d b, weighted d b hb, (p b hb).1⟩,
    ⟨cont_tail d, weighted_tail d, l.1⟩, ?_, 18 * C, function_bound d⟩
  exact continuous_const.mul ((((p (-1) (by norm_num)).2.add (p 1 (by norm_num)).2).sub
    (continuous_const.mul (p 0 (by norm_num)).2)).add (continuous_const.mul l.2))

end Arche.Lessons.Astra.GeoEight1.Estimates
