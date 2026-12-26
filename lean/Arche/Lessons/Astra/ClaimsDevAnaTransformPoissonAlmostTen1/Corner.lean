import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Corner

open MeasureTheory Set Real Asymptotics Filter Topology
open Complex (I)
open scoped FourierTransform
noncomputable section

def corner (a x : ℝ) : ℂ := ↑(exp (-2*π*a*|x|))

lemma transform {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (corner a) w = ↑(a / (π * (a^2 + w^2))) := by
  let A : ℂ := -2*π*(a+w*I)
  let B : ℂ := 2*π*(a-w*I)
  have hA : A.re < 0 := by
    simp [A]
    nlinarith [mul_pos pi_pos ha]
  have hB : 0 < B.re := by
    simp [B]
    positivity
  let g : ℝ → ℂ := fun x => Complex.exp (↑(-2*π*x*w)*I) * corner a x
  have ep : EqOn g (fun x : ℝ => Complex.exp (A*x)) (Ioi 0) := by
    intro x hx
    unfold g corner A
    rw [abs_of_pos (mem_Ioi.mp hx), Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have em : EqOn g (fun x : ℝ => Complex.exp (B*x)) (Iic 0) := by
    intro x hx
    unfold g corner B
    rw [abs_of_nonpos (mem_Iic.mp hx), Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have h : Integrable g := by
    have hu := ((integrableOn_exp_mul_complex_Ioi hA 0).congr_fun ep.symm measurableSet_Ioi).union
      ((integrableOn_exp_mul_complex_Iic hB 0).congr_fun em.symm measurableSet_Iic)
    simpa [← compl_Ioi] using hu
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  change (∫ x, g x) = _
  rw [← integral_add_compl measurableSet_Ioi h, compl_Ioi, setIntegral_congr_fun measurableSet_Ioi ep,
    setIntegral_congr_fun measurableSet_Iic em, integral_exp_mul_complex_Ioi hA,
    integral_exp_mul_complex_Iic hB]
  have na : A ≠ 0 := fun h => hA.ne (by rw [h]; simp)
  have nb : B ≠ 0 := fun h => hB.ne' (by rw [h]; simp)
  have nd : (↑(π*(a^2+w^2)):ℂ) ≠ 0 := by exact_mod_cast (show π*(a^2+w^2) ≠ 0 by positivity)
  rw [Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div]
  field_simp
  unfold A B
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma poisson {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ, corner a n = ∑' n : ℤ, 𝓕 (corner a) n := by
  have far : ∀ᶠ x in cocompact ℝ, 0 < |x| :=
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)
  have f : corner a =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    refine isBigO_iff.mpr ⟨2/(2*π*a)^2, ?_⟩
    filter_upwards [far] with x hx
    rw [corner, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
      Real.rpow_neg hx.le, Real.rpow_two, Real.norm_of_nonneg (by positivity),
      show -2*π*a*|x| = -(2*π*a*|x|) by ring, exp_neg]
    have h := pow_div_factorial_le_exp (2*π*a*|x|) (by positivity) 2
    norm_num [Nat.factorial] at h
    field_simp
    nlinarith
  have g : 𝓕 (corner a) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    refine isBigO_iff.mpr ⟨a/π, ?_⟩
    filter_upwards [far] with x hx
    rw [transform ha, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hx.le, Real.rpow_two, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [sq_abs x]
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay (f := corner a)
    (by unfold corner; fun_prop) one_lt_two f g 0
  simpa using h

def coth (x : ℝ) := cosh x / sinh x

lemma geometric {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ, corner a n = ↑(coth (π*a)) := by
  let q := exp (-2*π*a)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos pi_pos ha])
  let f : ℤ → ℝ := fun n => exp (-2*π*a*|(n:ℝ)|)
  have h : HasSum (fun n : ℕ => f n) (1-q)⁻¹ := by
    refine (hasSum_geometric_of_lt_one (exp_pos _).le hq).congr_fun ?_
    intro n
    simp [f, ← Real.exp_natCast_mul, mul_comm]
  have h' : HasSum (fun n : ℕ => f (-n)) (1-q)⁻¹ := by simpa [f] using h
  have s := HasSum.of_nat_of_neg (f := f) h h'
  have e : (1-q)⁻¹ + (1-q)⁻¹ - f 0 = coth (π*a) := by
    have hu : 0 < π*a := by positivity
    have he : exp (π*a) ≠ 0 := (exp_pos _).ne'
    have hne : exp (π*a) - exp (-(π*a)) ≠ 0 := sub_ne_zero.mpr
      (Real.exp_lt_exp.mpr (by linarith : -(π*a) < π*a)).ne'
    have hq' : q * exp (π*a) = exp (-(π*a)) := by
      unfold q
      rw [← exp_add]
      ring_nf
    rw [show f 0 = 1 by simp [f], coth, cosh_eq, sinh_eq]
    field_simp [sub_pos.mpr hq]
    nlinarith
  rw [e] at s
  exact (Complex.hasSum_ofReal.mpr s).tsum_eq

def term (a : ℝ) (k : ℤ) := 1 / ((k:ℝ)^2 + a^2)

lemma formula {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ, term a n = π / a * coth (π*a) := by
  have e := (geometric ha).symm.trans (poisson ha)
  have t (n : ℤ) : 𝓕 (corner a) n = ↑((a/π)*term a n) := by
    rw [transform ha]
    unfold term
    rw [add_comm (a^2)]
    congr 1
    field_simp
  simp_rw [t] at e
  rw [← Complex.ofReal_tsum, tsum_mul_left] at e
  rw [Complex.ofReal_injective e]
  field_simp

