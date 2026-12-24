import Arche.Lessons.Transform.Rules
import Arche.Lessons.Wavelets.Derivative

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate FourierTransform

namespace Arche.Lessons.Wavelets.OversamplingKernel

noncomputable section
open Complex (I)

/-- The kernel of the statement, with `l` for `λ`. -/
def K (l x : ℝ) : ℝ :=
  if x = 0 then l else
    Real.sin (π * l * x) * Real.sin (π * (l-1) * x) / (π^2 * (l-1) * x^2)

/-- The window: the length of the common part of two intervals, divided by `l-1`. -/
def κ (l ξ : ℝ) : ℝ :=
  volume.real (Icc (ξ - (l-1)/2) (ξ + (l-1)/2) ∩ Icc (-l/2) (l/2)) / (l-1)

lemma κ_eq (l ξ : ℝ) : κ l ξ =
    max (min (ξ + (l-1)/2) (l/2) - max (ξ - (l-1)/2) (-l/2)) 0 / (l-1) := by
  rw [κ, Icc_inter_Icc, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']

variable {l : ℝ} (hl : 1 < l)
include hl

/-! ### Step 1. The window and its transform -/

omit hl in
lemma κ_cont : Continuous (κ l) := by
  rw [show κ l = _ from funext (κ_eq l)]
  fun_prop

lemma κ_nonneg (ξ : ℝ) : 0 ≤ κ l ξ := div_nonneg measureReal_nonneg (by linarith)

lemma κ_one {ξ : ℝ} (h : |ξ| ≤ 1/2) : κ l ξ = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [κ_eq, min_eq_left (by linarith), max_eq_left (by linarith : -l/2 ≤ ξ - (l-1)/2),
    max_eq_left (by linarith), div_eq_one_iff_eq (by linarith)]
  ring

omit hl in
lemma κ_zero {ξ : ℝ} (h : l - 1/2 ≤ |ξ|) : κ l ξ = 0 := by
  rw [κ_eq, div_eq_zero_iff]
  left
  apply max_eq_right
  rcases le_abs'.mp h with h | h
  · have a := min_le_left (ξ + (l-1)/2) (l/2)
    have b := le_max_right (ξ - (l-1)/2) (-l/2)
    linarith
  · have a := min_le_right (ξ + (l-1)/2) (l/2)
    have b := le_max_left (ξ - (l-1)/2) (-l/2)
    linarith

omit hl in
/-- The function that is one on `[-h,h]`. -/
def bx (h : ℝ) : ℝ → ℂ := (Icc (-h) h).indicator fun _ => 1

omit hl in
lemma bx_int (h : ℝ) : Integrable (bx h) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (by simp)

omit hl in
lemma bx_hat {h : ℝ} (hh : 0 ≤ h) (w : ℝ) :
    𝓕 (bx h) w = ((if w = 0 then 2 * h else Real.sin (2 * π * h * w) / (π * w) : ℝ) : ℂ) := by
  have e : 𝓕 (bx h) w = 𝓕 (Derivative.box (-h) h) w := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (-h)] with x hx
    congr 1
    simp only [bx, Derivative.box, indicator, mem_Icc, mem_Ioc]
    congr 1
    exact propext ⟨fun p => ⟨lt_of_le_of_ne p.1 hx.symm, p.2⟩, fun p => ⟨p.1.le, p.2⟩⟩
  have c := Derivative.box_hat (show -h ≤ h by linarith) w
  rw [← e] at c
  have r : (∫ t in (-h)..h, Complex.exp (2 * π * I * w * t)) =
      ((if w = 0 then 2 * h else Real.sin (2 * π * h * w) / (π * w) : ℝ) : ℂ) := by
    split_ifs with hw
    · subst hw; simp; ring
    · have p := Derivative.wave_integral (-h) h w hw
      have z : (2 * π * I * w : ℂ) ≠ 0 := by simp [hw, Real.pi_ne_zero]
      rw [← eq_div_iff z] at p
      rw [p, div_eq_iff z]
      have s := Complex.two_sin (2 * π * h * w)
      push_cast
      rw [show (2 * π * I * h * w : ℂ) = 2 * π * h * w * I by ring,
        show (2 * π * I * -h * w : ℂ) = -(2 * π * h * w) * I by ring]
      have p0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have w0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw
      have k : Complex.sin (2 * π * h * w) / (π * w) * (2 * π * I * w) =
          2 * Complex.sin (2 * π * h * w) * I := by field_simp
      rw [k, s]
      linear_combination (Complex.exp (2 * π * h * w * I) -
        Complex.exp (-(2 * π * h * w) * I)) * Complex.I_sq
  rw [r] at c
  rw [← Complex.conj_conj (𝓕 (bx h) w), c, Complex.conj_ofReal]

omit hl in
/-- The window is a convolution of two boxes. -/
lemma κ_conv (ξ : ℝ) :
    (κ l ξ : ℂ) = ((l-1 : ℝ) : ℂ)⁻¹ * ∫ y, bx ((l-1)/2) (ξ - y) * bx (l/2) y := by
  have e : (fun y => bx ((l-1)/2) (ξ - y) * bx (l/2) y) =
      (Icc (ξ - (l-1)/2) (ξ + (l-1)/2) ∩ Icc (-l/2) (l/2)).indicator fun _ => (1:ℂ) := by
    funext y
    have a : ξ - y ∈ Icc (-((l-1)/2)) ((l-1)/2) ↔ y ∈ Icc (ξ - (l-1)/2) (ξ + (l-1)/2) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [bx, indicator, a, mem_inter_iff, neg_div]
    by_cases h1 : y ∈ Icc (ξ - (l-1)/2) (ξ + (l-1)/2) <;>
      by_cases h2 : y ∈ Icc (-(l/2)) (l/2) <;> simp [h1, h2]
  rw [e, integral_indicator (measurableSet_Icc.inter measurableSet_Icc), setIntegral_const, κ,
    Complex.real_smul, mul_one, div_eq_inv_mul]
  push_cast; rfl

omit hl in
lemma κ_int : Integrable fun ξ => (κ l ξ : ℂ) := by
  have h := (Transform.Rules.products (bx_int ((l-1)/2)) (bx_int (l/2))).2.2.1
  exact (h.const_mul ((l-1 : ℝ) : ℂ)⁻¹).congr (Eventually.of_forall fun ξ => (κ_conv ξ).symm)

omit hl in
lemma K_even (x : ℝ) : K l (-x) = K l x := by
  simp only [K, neg_eq_zero, mul_neg, Real.sin_neg, neg_sq, neg_mul, neg_neg]

/-- `K` is the transform of the window. -/
lemma κ_hat (w : ℝ) : 𝓕 (fun ξ => (κ l ξ : ℂ)) w = (K l w : ℂ) := by
  have h := (Transform.Rules.products (bx_int ((l-1)/2)) (bx_int (l/2))).2.2.2 w
  have e : 𝓕 (fun ξ => (κ l ξ : ℂ)) w = ((l-1 : ℝ) : ℂ)⁻¹ *
      𝓕 (fun ξ => ∫ y, bx ((l-1)/2) (ξ - y) * bx (l/2) y) w := by
    simp only [Real.fourier_real_eq_integral_exp_smul, κ_conv, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; funext v; ring
  rw [e, h, bx_hat (by linarith), bx_hat (by linarith), ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have l1 : l - 1 ≠ 0 := by linarith
  rw [K]
  split_ifs with hw
  · field_simp
  · rw [show 2 * π * ((l-1)/2) * w = π * (l-1) * w by ring, show 2 * π * (l/2) * w = π * l * w by ring]
    field_simp

/-- `K(x) = ∫ κ(ξ) e^{2πixξ} dξ`. -/
lemma K_eq (x : ℝ) : (K l x : ℂ) = ∫ ξ, (κ l ξ : ℂ) * Complex.exp (2 * π * I * x * ξ) := by
  rw [← K_even, ← κ_hat hl, Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext ξ
  rw [smul_eq_mul, mul_comm]; push_cast; ring_nf

/-! ### Step 4. The bounds for the kernel -/

lemma K_le (x : ℝ) : |K l x| ≤ l := by
  have z := K_eq hl 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at z
  rw [integral_complex_ofReal, Complex.ofReal_inj, K, ite_eq_left rfl] at z
  rw [← Real.norm_eq_abs, ← Complex.norm_real, K_eq hl]
  refine (norm_integral_le_integral_norm _).trans_eq (Eq.trans ?_ z.symm)
  congr 1; funext ξ
  rw [norm_mul, Derivative.wave_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (κ_nonneg hl ξ)]

lemma K_decay {x r : ℝ} (hr : 0 < r) (h : r ≤ |x|) : |K l x| ≤ 1 / (π^2 * (l-1) * r^2) := by
  have hx : x ≠ 0 := by rintro rfl; simp at h; linarith
  have l1 : 0 < l - 1 := by linarith
  rw [K, ite_eq_right hx, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ π^2 * (l-1) * x^2 by positivity)]
  have a := Real.abs_sin_le_one (π * l * x)
  have b := Real.abs_sin_le_one (π * (l-1) * x)
  have q : r^2 ≤ x^2 := by rw [← sq_abs x]; gcongr
  gcongr
  exact (mul_le_mul a b (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit hl in
/-- The majorant for `0 ≤ x ≤ 1/l`. -/
def bound (l : ℝ) (n : ℤ) : ℝ :=
  if 2 ≤ |n| then l^2 / (π^2 * (l-1) * (|(n:ℝ)| - 1)^2) else l

lemma bound_nonneg (n : ℤ) : 0 ≤ bound l n := by
  have : 0 < l - 1 := by linarith
  unfold bound; split <;> positivity

lemma bound_summable : Summable (bound l) := by
  have l1 : 0 < l - 1 := by linarith
  have s : Summable fun n : ℤ => (l^2 * 4 / (π^2 * (l-1))) * (1 / (n:ℝ)^2) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  refine s.of_norm_bounded_eventually ?_
  have fin : {n : ℤ | ¬ 2 ≤ |n|}.Finite :=
    (finite_Icc (-2 : ℤ) 2).subset fun n hn => by
      rw [mem_ofPred_eq, not_le] at hn
      exact abs_le.mp hn.le
  filter_upwards [fin.compl_mem_cofinite] with n hn
  have h2 : 2 ≤ |n| := not_not.mp hn
  have h2' : (2:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast h2
  rw [Real.norm_eq_abs, abs_of_nonneg (bound_nonneg hl n), bound, ite_eq_left h2]
  have q : (n:ℝ)^2 ≤ 4 * (|(n:ℝ)| - 1)^2 := by
    rw [← sq_abs (n:ℝ)]; nlinarith
  have p1 : 0 < |(n:ℝ)| - 1 := by linarith
  have p2 : 0 < (n:ℝ)^2 := by rw [← sq_abs]; positivity
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ l^2 * (π^2 * (l-1)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left q this]

lemma K_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/l) (n : ℤ) : |K l (x - n/l)| ≤ bound l n := by
  have lp : 0 < l := by linarith
  unfold bound
  split_ifs with h
  · have h' : (2:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast h
    have r : 0 < (|(n:ℝ)| - 1)/l := div_pos (by linarith) lp
    refine (K_decay hl r ?_).trans_eq ?_
    · have t := abs_sub_abs_le_abs_sub ((n:ℝ)/l) x
      rw [abs_div, abs_of_pos lp, abs_of_nonneg h0, abs_sub_comm] at t
      rw [sub_div]; linarith
    · have : |(n:ℝ)| - 1 ≠ 0 := by linarith
      have : l - 1 ≠ 0 := by linarith
      field_simp
  · exact K_le hl _

/-- Step 4: the sum does not change if `x` is replaced by `x + 1/l`, so one may take
`0 ≤ x ≤ 1/l`. -/
lemma K_sum (x : ℝ) : Summable (fun n : ℤ => |K l (x - n/l)|) ∧
    ∑' n : ℤ, |K l (x - n/l)| ≤ ∑' n, bound l n := by
  have lp : 0 < l := by linarith
  let j := ⌊x * l⌋
  let x' := x - j/l
  have h0 : 0 ≤ x' := by
    have := Int.floor_le (x * l)
    simp only [x', sub_nonneg]; rwa [div_le_iff₀ lp]
  have h1 : x' ≤ 1/l := by
    have := (Int.lt_floor_add_one (x * l)).le
    simp only [x', sub_le_iff_le_add, ← add_div]; rw [le_div_iff₀ lp]; linarith
  have e (n : ℤ) : |K l (x - n/l)| = |K l (x' - (Equiv.subRight j n : ℤ)/l)| := by
    congr 2; simp only [x', Equiv.subRight_apply]; push_cast; ring
  have s : Summable fun n : ℤ => |K l (x' - n/l)| :=
    (bound_summable hl).of_nonneg_of_le (fun _ => abs_nonneg _) (K_near hl h0 h1)
  simp only [e]
  refine ⟨(Equiv.subRight j).summable_iff.mpr s, ?_⟩
  rw [(Equiv.subRight j).tsum_eq (fun n : ℤ => |K l (x' - n/l)|)]
  exact s.tsum_le_tsum (K_near hl h0 h1) (bound_summable hl)

end
end Arche.Lessons.Wavelets.OversamplingKernel
