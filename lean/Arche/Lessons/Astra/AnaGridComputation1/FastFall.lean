import Arche.Lessons.Astra.AnaGridComputation1.Aliasing

noncomputable section
open Complex Set Filter Topology
open scoped Real
namespace Arche.Lessons.Astra.AnaGridComputation1.FastFall
open Aliasing

def strip (a : ℝ) := {z : ℂ | |z.im| < a}

variable {a M : ℝ} {f : ℂ → ℂ}

set_option maxHeartbeats 800000 in
lemma shift (hf : DifferentiableOn ℂ f (strip a))
    (hm : ∀ z ∈ strip a, ‖f z‖ ≤ M) (hp : ∀ z ∈ strip a, f (z + 2 * π) = f z)
    (j : ℤ) (y : ℝ) (hy : |y| < a) :
    ‖coeff (fun x : ℝ => f x) j‖ ≤ M * Real.exp (j * y) := by
  let g (z : ℂ) := Complex.exp (-I * j * z) * f z
  have hside : ∀ t ∈ uIcc 0 y, |t| < a := by
    intro t ht
    rw [mem_uIcc] at ht
    rw [abs_lt] at hy ⊢
    rcases ht with h | h <;> constructor <;> linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (⟨0,0⟩ : ℂ) ⟨2*π,y⟩ (by
      have dg : Differentiable ℂ (fun z : ℂ => Complex.exp (-I * j * z)) := by fun_prop
      apply (dg.differentiableOn.mul hf).mono
      intro z hz
      rw [mem_reProdIm] at hz
      exact hside _ hz.2)
  have hs : (∫ t : ℝ in 0..y, g (↑(2*π : ℝ) + t*I)) =
      ∫ t : ℝ in 0..y, g (↑(0:ℝ) + t*I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hft := hp (t*I) (by simpa [strip] using hside t ht)
    simp only [g, ofReal_mul, ofReal_ofNat, ofReal_zero, zero_add]
    rw [add_comm, hft, show -I * j * (t*I + 2*π) =
      -I * j * (t*I) + ↑(-j) * (2*π*I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp only at hrect
  rw [hs, add_sub_cancel_right, sub_eq_zero] at hrect
  simp only [ofReal_zero, zero_mul, add_zero] at hrect
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (f := fun x => g (x + y*I)) (C := M * Real.exp (j*y)) (by
      intro x _
      dsimp [g]
      rw [norm_mul, Complex.norm_exp, mul_comm]
      refine (mul_le_mul_of_nonneg_right (hm _ (by simpa [strip] using hy)) (Real.exp_pos _).le).trans ?_
      simp [Complex.mul_re, Complex.mul_im])
  unfold coeff
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  have hw : ∀ x : ℝ, AddCircle.fourier (-j) (x : AddCircle (2*π)) • f x = g x := by
    intro x
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    unfold g
    push_cast
    congr 2
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    <;> ring
  simp_rw [hw]
  rw [hrect, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
    inv_mul_le_iff₀ (by positivity), mul_comm]
  simpa [abs_of_pos Real.pi_pos] using hnorm

lemma decay (ha : 0 < a) (hf : DifferentiableOn ℂ f (strip a))
    (hm : ∀ z ∈ strip a, ‖f z‖ ≤ M) (hp : ∀ z ∈ strip a, f (z + 2 * π) = f z)
    (j : ℤ) :
    ‖coeff (fun x : ℝ => f x) j‖ ≤ M * Real.exp (-a * |(j : ℝ)|) := by
  have ht : Tendsto (fun b : ℝ => M * Real.exp (-b * |(j : ℝ)|)) (𝓝[<] a)
      (𝓝 (M * Real.exp (-a * |(j : ℝ)|))) :=
    (show Continuous (fun b : ℝ => M * Real.exp (-b * |(j : ℝ)|)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with b hb hb0
  change b < a at hb
  change 0 < b at hb0
  rcases le_total 0 (j : ℝ) with hj | hj
  · rw [abs_of_nonneg hj, mul_comm (-b)]
    exact shift hf hm hp j (-b) (by rwa [abs_neg, abs_of_pos hb0])
  · rw [abs_of_nonpos hj, neg_mul_neg, mul_comm b]
    exact shift hf hm hp j b (by rwa [abs_of_pos hb0])

