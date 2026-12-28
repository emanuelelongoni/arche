import Mathlib

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.NtExplicit1.Waves

open Set Filter Complex MeasureTheory
open scoped Real Topology ComplexConjugate

def ell (x : ℝ) (ρ : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), (x : ℂ) ^ (ρ - y) / (ρ - y)

variable {x : ℝ} {ρ : ℂ}

lemma ne (h : ρ.im ≠ 0) (y : ℝ) : ρ - y ≠ 0 := by
  intro e
  have := congrArg Complex.im e
  simp [h] at this

def term (x : ℝ) (ρ : ℂ) (k : ℕ) (y : ℝ) : ℂ := (x : ℂ) ^ (ρ - y) / (ρ - y)^k

lemma major (hx : 2 ≤ x) (h : ρ.im ≠ 0) (k : ℕ) (y : ℝ) :
    ‖term x ρ k y‖ ≤ (x ^ ρ.re / |ρ.im|^k) * Real.exp (-Real.log x * y) := by
  have xp : 0 < x := by linarith
  have le : |ρ.im| ≤ ‖ρ - y‖ := by simpa using abs_im_le_norm (ρ - y)
  rw [term,norm_div,norm_pow,norm_cpow_eq_rpow_re_of_pos xp,sub_re,ofReal_re]
  rw [Real.rpow_sub xp, Real.rpow_def_of_pos xp y, neg_mul,Real.exp_neg]
  calc
    _ ≤ (x ^ ρ.re / Real.exp (Real.log x * y)) / |ρ.im|^k :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (abs_pos.mpr h) _) (pow_le_pow_left₀
        (abs_nonneg _) le k)
    _ = _ := by ring

lemma term_integrable (hx : 2 ≤ x) (h : ρ.im ≠ 0) (k : ℕ) :
    IntegrableOn (term x ρ k) (Ioi 0) := by
  have hc : Continuous (term x ρ k) :=
    (continuous_const.cpow (continuous_const.sub continuous_ofReal)
      (fun _ => Or.inl (show 0 < (x : ℂ).re by rw [ofReal_re];linarith))).div ((continuous_const.sub continuous_ofReal).pow k)
        (fun y => pow_ne_zero k (ne h y))
  have hl := Real.log_pos (show 1 < x by linarith)
  exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul
    (x ^ ρ.re / |ρ.im|^k)).mono' hc.aestronglyMeasurable (Eventually.of_forall (major hx h k))

lemma integrable (hx : 2 ≤ x) (h : ρ.im ≠ 0) :
    IntegrableOn (fun y : ℝ => (x : ℂ) ^ (ρ - y) / (ρ - y)) (Ioi 0) := by
  have a := term_integrable hx h 1
  unfold term at a
  simpa only [pow_one] using a

lemma term_limit (hx : 2 ≤ x) (h : ρ.im ≠ 0) (k : ℕ) :
    Tendsto (term x ρ k) atTop (𝓝 0) := by
  have hl := Real.log_pos (show 1 < x by linarith)
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hl).mpr tendsto_id)
  apply squeeze_zero_norm (major hx h k)
  simpa [Function.comp_def, neg_mul] using hv.const_mul (x ^ ρ.re / |ρ.im|^k)

lemma differential (hx : 2 ≤ x) (h : ρ.im ≠ 0) (y : ℝ) :
    HasDerivAt (term x ρ 1) (term x ρ 2 y - (Real.log x : ℂ) * term x ρ 1 y) y := by
  have xp : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have d := (hasDerivAt_id' (y : ℂ)).const_sub ρ
  have a := ((d.const_cpow (c := (x : ℂ)) (Or.inl xp)).div d (ne h y)).comp_ofReal
  rw [← Complex.ofReal_log (show 0 ≤ x by linarith)] at a
  unfold term
  simp only [pow_one]
  convert a using 1
  field_simp [ne h y]
  ring


/-- Integrating the derivative of the quotient gives the integration by
parts identity, with the upper endpoint vanishing exponentially. -/
lemma by_parts (hx : 2 ≤ x) (h : ρ.im ≠ 0) :
    ell x ρ = (x : ℂ)^ρ / (ρ * Real.log x) +
      (∫ y in Ioi (0 : ℝ), term x ρ 2 y) / Real.log x := by
  have lg : (Real.log x : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.log_pos (by linarith : 1 < x)).ne'
  have nz : ρ ≠ 0 := by rintro rfl; simp at h
  have h₁ := term_integrable hx h 1
  have h₂ := term_integrable hx h 2
  have a := integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => differential hx h y)
    (h₂.sub (h₁.const_mul (Real.log x : ℂ))) (term_limit hx h 1)
  rw [integral_sub h₂ (h₁.const_mul _),integral_const_mul] at a
  have eq : (∫ y in Ioi (0 : ℝ), term x ρ 1 y) = ell x ρ := by simp [term,ell]
  rw [eq,show term x ρ 1 0 = (x : ℂ)^ρ / ρ by simp [term]] at a
  field_simp [nz,lg] at a ⊢
  linear_combination -a

lemma remainder_bound (hx : 2 ≤ x) (h : ρ.im ≠ 0) :
    ‖(∫ y in Ioi (0 : ℝ), term x ρ 2 y) / (Real.log x : ℂ)‖ ≤
      x ^ ρ.re / (ρ.im^2 * Real.log x^2) := by
  have hl := Real.log_pos (show 1 < x by linarith)
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul
    (x ^ ρ.re / |ρ.im|^2)
  have hv := norm_integral_le_of_norm_le hi (Eventually.of_forall (major hx h 2))
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hl),mul_zero,Real.exp_zero,
    neg_div_neg_eq,sq_abs] at hv
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le]
  exact (div_le_div_of_nonneg_right hv hl.le).trans_eq (by ring)


lemma conjugate (hx : 2 ≤ x) (ρ : ℂ) : ell x (conj ρ) = conj (ell x ρ) := by
  have ha : (x : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg (by linarith)]
    exact Real.pi_pos.ne
  unfold ell
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have eq : conj ρ - (y : ℂ) = conj (ρ-y) := by simp
  dsimp only
  rw [eq,cpow_conj _ _ ha,conj_ofReal,map_div₀]

lemma phase (hx : 2 ≤ x) (ρ : ℂ) :
    (x : ℂ)^ρ / (ρ * Real.log x) = ((x^ρ.re / (‖ρ‖ * Real.log x) : ℝ) : ℂ) *
      Complex.exp (((ρ.im * Real.log x - ρ.arg : ℝ) : ℂ) * I) := by
  have xp : 0 < x := by linarith
  have a : (x : ℂ)^ρ = ((x^ρ.re : ℝ) : ℂ) * Complex.exp ((ρ.im * Real.log x : ℝ) * I) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr xp.ne'), ← ofReal_log xp.le,
      Real.rpow_def_of_pos xp, ofReal_exp,← Complex.exp_add,ofReal_mul,ofReal_mul]
    congr 1
    calc
      _ = (Real.log x : ℂ) * (ρ.re + ρ.im * I) := by rw [re_add_im]
      _ = _ := by ring
  rw [a,ofReal_div,ofReal_mul,ofReal_sub,sub_mul,Complex.exp_sub]
  simp only [ofReal_mul]
  conv_lhs => rhs; lhs; rw [← norm_mul_exp_arg_mul_I ρ]
  ring

/-- Step 6, part (d). The statement holds for every point in the upper
half-plane, with a real error for the conjugate pair. -/
theorem waves (hx : 2 ≤ x) (h : 0 < ρ.im) :
    ∃ q : ℝ, ell x ρ + ell x (conj ρ) =
        ((2 * x^ρ.re / (‖ρ‖ * Real.log x) * Real.cos (ρ.im * Real.log x - ρ.arg) + q : ℝ) : ℂ) ∧
      |q| ≤ 2 * x^ρ.re / (ρ.im^2 * Real.log x^2) := by
  let R := (∫ y in Ioi (0 : ℝ), term x ρ 2 y) / (Real.log x : ℂ)
  refine ⟨2 * R.re,?_,?_⟩
  · rw [conjugate hx,by_parts hx h.ne',phase hx]
    change _ + conj (_ + R) = _
    apply Complex.ext
    · simp only [R,add_re,conj_re,re_ofReal_mul,ofReal_re,exp_ofReal_mul_I_re]
      ring
    · simp only [R,conj_im,add_im,ofReal_im,add_neg_cancel]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm R).trans (remainder_bound hx h.ne'))
      (by norm_num)

end Arche.Lessons.Astra.NtExplicit1.Waves
