import Mathlib

/-! Periodic integrable functions on the line, their coefficients, partial sums and averages,
as in ana.fourier.coefficients, with the integral formula for a finite combination of waves. -/
open MeasureTheory Filter Topology
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.Shared

/-- The pure wave `e_n(x) = e^{2πinx}`. -/
def wave (n : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * n * x)

/-- Periodic with period one and integrable over one period. -/
structure Per (f : ℝ → ℂ) : Prop where
  periodic : Function.Periodic f 1
  integrable : IntervalIntegrable f volume 0 1

/-- The Fourier coefficient `∫₀¹ f(x) e^{-2πinx} dx`. -/
def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ := ∫ x in (0:ℝ)..1, f x * wave (-n) x

/-- The symmetric partial sum. -/
def S (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N:ℤ)) N, coeff f n * wave n x

/-- The average of the first `N` partial sums. -/
def sigma (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ := (∑ k ∈ Finset.range N, S f k x) / N

/-- The kernel of the partial sums, in its real form. -/
def D (N : ℕ) (t : ℝ) : ℝ := 1 + 2 * ∑ k ∈ Finset.range N, Real.cos (2 * π * (k + 1) * t)

/-- The symmetric difference from a value. -/
def phi (f : ℝ → ℂ) (x : ℝ) (s : ℂ) (t : ℝ) : ℂ := f (x + t) + f (x - t) - 2 * s

@[fun_prop] lemma wave_cont (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop
@[fun_prop] lemma D_cont (N : ℕ) : Continuous (D N) := by unfold D; fun_prop

lemma wave_norm (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by simp [wave, Complex.norm_exp]
@[simp] lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]
@[simp] lemma wave_at (n : ℤ) : wave n 0 = 1 := by simp [wave]

lemma wave_mul (m n : ℤ) (x : ℝ) : wave m x * wave n x = wave (m + n) x := by
  simp only [wave, ← Complex.exp_add]; push_cast; ring_nf

lemma wave_sub (n : ℤ) (x y : ℝ) : wave n (x - y) = wave n x * wave (-n) y := by
  simp only [wave, ← Complex.exp_add]; push_cast; ring_nf

lemma wave_neg (n : ℤ) (x : ℝ) : wave n (-x) = wave (-n) x := by
  simp only [wave]; push_cast; ring_nf

lemma wave_per (n : ℤ) : Function.Periodic (wave n) 1 := by
  intro x
  rw [wave, wave, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

lemma wave_trig (n : ℤ) (x : ℝ) :
    wave n x = (Real.cos (2*π*n*x) : ℂ) + (Real.sin (2*π*n*x) : ℂ) * Complex.I := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, wave]
  push_cast; ring_nf

lemma wave_fourier (n : ℤ) (x : ℝ) : AddCircle.fourier n (x : AddCircle (1:ℝ)) = wave n x := by
  rw [AddCircle.fourier_coe_apply, wave]; push_cast; ring_nf

lemma wave_mean (n : ℤ) : (∫ x in (0:ℝ)..1, wave n x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · unfold wave
    have hc : (2 * π * Complex.I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, h]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (2 * π * Complex.I * n * (1:ℝ)) = 1 := by
      have := wave_per n 0
      simpa [wave] using this
    rw [this]; simp

lemma wave_mean' (n : ℤ) : (∫ x in (-(1/2):ℝ)..(1/2), wave n x) = if n = 0 then 1 else 0 := by
  rw [← wave_mean]
  have := (wave_per n).intervalIntegral_add_eq (-(1/2)) 0
  norm_num at this
  convert this using 2

/-- The bridge to Mathlib's coefficients on the circle. -/
lemma bridge (g : AddCircle (1:ℝ) → ℂ) (n : ℤ) :
    coeff (fun x : ℝ => g x) n = AddCircle.fourierCoeff g n := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, coeff]
  simp only [wave_fourier, smul_eq_mul, zero_add, div_one, one_smul]
  exact intervalIntegral.integral_congr fun x _ => mul_comm _ _

namespace Per
variable {f : ℝ → ℂ} (hf : Per f)
include hf

lemma int (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.periodic.intervalIntegrable₀ one_ne_zero hf.integrable a b

lemma right (x a b : ℝ) : IntervalIntegrable (fun t => f (x + t)) volume a b := by
  simpa using (hf.int (x + a) (x + b)).comp_add_left x

lemma left (x a b : ℝ) : IntervalIntegrable (fun t => f (x - t)) volume a b := by
  simpa using (hf.int (x - a) (x - b)).comp_sub_left x

lemma phi_int (x : ℝ) (s : ℂ) (a b : ℝ) : IntervalIntegrable (phi f x s) volume a b :=
  ((hf.right x a b).add (hf.left x a b)).sub intervalIntegrable_const

/-- One term: insert the definition of the coefficient and use the periodicity. -/
lemma term (n : ℤ) (x : ℝ) :
    coeff f n * wave n x = ∫ t in (-(1/2):ℝ)..(1/2), f (x - t) * wave n t := by
  have h1 : (∫ t in (-(1/2):ℝ)..(1/2), f (x - t) * wave n t)
      = ∫ y in (x - 1/2)..(x - 1/2 + 1), f y * wave n (x - y) := by
    have := intervalIntegral.integral_comp_sub_left (a := -(1/2)) (b := 1/2)
      (fun y => f y * wave n (x - y)) x
    simp only [sub_sub_cancel] at this
    rw [this]; congr 1; ring
  have per : Function.Periodic (fun y => f y * wave n (x - y)) 1 := by
    intro y
    simp only [hf.periodic y]
    rw [show x - (y + 1) = x - y - 1 by ring, (wave_per n).sub_eq]
  rw [h1, per.intervalIntegral_add_eq _ 0, zero_add, coeff, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [wave_sub]; ring

/-- A finite combination of the terms of the series is an integral against a kernel. -/
lemma conv (s : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    ∑ n ∈ s, c n * (coeff f n * wave n x) =
      ∫ t in (-(1/2):ℝ)..(1/2), f (x - t) * ∑ n ∈ s, c n * wave n t := by
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun n _ => (hf.left x _ _).mul_continuousOn (by fun_prop)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hf.term, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- Put `t` and `-t` together for an even kernel. -/
lemma fold {K : ℝ → ℂ} (hK : Continuous K) (even : ∀ t, K (-t) = K t) (x : ℝ) :
    (∫ t in (-(1/2):ℝ)..(1/2), f (x - t) * K t) =
      ∫ t in (0:ℝ)..(1/2), (f (x + t) + f (x - t)) * K t := by
  have i1 (a b : ℝ) : IntervalIntegrable (fun t => f (x - t) * K t) volume a b :=
    (hf.left x _ _).mul_continuousOn hK.continuousOn
  have i2 : IntervalIntegrable (fun t => f (x + t) * K t) volume 0 (1/2) :=
    (hf.right x _ _).mul_continuousOn hK.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 _ 0) (i1 0 _)]
  have : (∫ t in (-(1/2):ℝ)..0, f (x - t) * K t) = ∫ t in (0:ℝ)..(1/2), f (x + t) * K t := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp only [even, sub_neg_eq_add, neg_zero]
  rw [this, ← intervalIntegral.integral_add i2 (i1 0 _)]
  exact intervalIntegral.integral_congr fun t _ => by ring

end Per

lemma per_const (c : ℂ) : Per (fun _ => c) := ⟨fun _ => rfl, intervalIntegrable_const⟩
lemma per_cont {f : ℝ → ℂ} (h : Function.Periodic f 1) (hc : Continuous f) : Per f :=
  ⟨h, hc.intervalIntegrable _ _⟩

/-- Pair the frequencies `k` and `-k`. -/
lemma pair (a : ℤ → ℂ) (N : ℕ) : ∑ n ∈ Finset.Icc (-(N:ℤ)) N, a n =
    a 0 + ∑ k ∈ Finset.range N, (a (k + 1) + a (-(k + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
        insert ((N:ℤ)+1) (insert (-((N:ℤ)+1)) (Finset.Icc (-(N:ℤ)) N)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- The kernel is the sum of the waves with `|n| ≤ N`. -/
lemma D_waves (N : ℕ) (t : ℝ) : (D N t : ℂ) = ∑ n ∈ Finset.Icc (-(N:ℤ)) N, wave n t := by
  rw [pair, D, wave_zero]
  push_cast
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [wave_trig]
  push_cast
  rw [show (2 * π * -((k:ℂ) + 1) * t : ℂ) = -(2*π*(k+1)*t) by ring, Complex.cos_neg,
    Complex.sin_neg]
  ring

/-- Count from zero instead of one. -/
lemma sum_shift {E : Type*} [AddCommMonoid E] (F : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, F k = ∑ k ∈ Finset.range n, F (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma D_even (N : ℕ) (t : ℝ) : D N (-t) = D N t := by simp [D]

lemma two_t_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) : 2 * t ≤ Real.sin (π * t) := by
  have := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith [Real.pi_pos])
  have e : 2 / π * (π * t) = 2 * t := by field_simp
  linarith

end Arche.Lessons.FourierPointwise.Shared
