import Arche.Lessons.Astra.AnaGridComputation2.Unique
import Arche.Lessons.Astra.AnaGridComputation2.Tail

namespace Arche.Lessons.Astra.AnaGridComputation2.Equation

open Arche.Lessons.Astra.AnaGridComputation1.Aliasing
open Complex
open scoped Real
noncomputable section

def weight (j : ℤ) (x : ℝ) := wave j x / ((1 + (j:ℝ)^2 : ℝ) : ℂ)

def sol (f : ℝ → ℂ) (x : ℝ) := ∑' j, coeff f j * weight j x

def approxGrid (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :=
  ∑ j ∈ band n, gamma n f j * weight j x

def Solves (f u : ℝ → ℂ) :=
  Function.Periodic u (2*π) ∧ Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
  Continuous (deriv (deriv u)) ∧ ∀ x, -deriv (deriv u) x + u x = f x

lemma bound (j : ℤ) (x : ℝ) :
    ‖weight j x‖ ≤ 1 ∧ ‖weight j x * (j*I)‖ ≤ 1 ∧ ‖weight j x * (j*I) * (j*I)‖ ≤ 1 := by
  have h : 0 < 1+(j:ℝ)^2 := by positivity
  simp only [weight, norm_mul, norm_div, size, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h, Complex.norm_intCast, norm_I, mul_one]
  have a : |(j:ℝ)| ≤ 1 + (j:ℝ)^2 := by nlinarith [sq_abs (j:ℝ),sq_nonneg (|(j:ℝ)|-1)]
  constructor
  · exact (div_le_one h).mpr (by nlinarith)
  constructor
  · field_simp
    exact a
  · field_simp
    nlinarith [sq_abs (j:ℝ)]

lemma dw (j : ℤ) (x : ℝ) : HasDerivAt (weight j) (weight j x * (j*I)) x := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
  convert (((h.mul_const I).const_mul (j:ℂ)).cexp.div_const ((1+(j:ℝ)^2:ℝ):ℂ)) using 1
  all_goals first | rfl | (unfold weight wave; ring)

lemma identity (j : ℤ) (x : ℝ) :
    weight j x - weight j x * (j*I) * (j*I) = wave j x := by
  have h : ((1+(j:ℝ)^2:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  unfold weight
  field_simp
  push_cast
  linear_combination -wave j x * j^2 * Complex.I_sq

lemma period (f : ℝ → ℂ) : Function.Periodic (sol f) (2*π) := by
  intro x
  unfold sol
  apply tsum_congr
  intro j
  simp only [weight,wave,ofReal_add,ofReal_mul,ofReal_ofNat,add_mul,mul_add,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem solve (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) : Solves f (sol f) := by
  let a (j : ℤ) (x : ℝ) := coeff f j * weight j x
  let b (j : ℤ) (x : ℝ) := coeff f j * (weight j x * (j*I))
  let c (j : ℤ) (x : ℝ) := coeff f j * (weight j x * (j*I) * (j*I))
  have ha (j x) : ‖a j x‖ ≤ ‖coeff f j‖ := by
    unfold a
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound j x).1
  have hb (j x) : ‖b j x‖ ≤ ‖coeff f j‖ := by
    unfold b
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound j x).2.1
  have H : ∀ x, HasDerivAt (sol f) (∑' j, b j x) x :=
    hasDerivAt_tsum hc (fun j x => (dw j x).const_mul (coeff f j)) hb
      (Summable.of_norm_bounded hc (fun j => ha j 0))
  have e : deriv (sol f) = fun x => ∑' j, b j x := funext fun x => (H x).deriv
  have Hc (j x) : ‖c j x‖ ≤ ‖coeff f j‖ := by
    unfold c
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound j x).2.2
  have K : ∀ x, HasDerivAt (deriv (sol f)) (∑' j, c j x) x := by
    rw [e]
    exact hasDerivAt_tsum hc (fun j x => ((dw j x).mul_const (j*I)).const_mul (coeff f j))
      Hc (Summable.of_norm_bounded hc (fun j => hb j 0))
  have eq (x : ℝ) : -deriv (deriv (sol f)) x + sol f x = f x := by
    rw [(K x).deriv,neg_add_eq_sub]
    change (∑' j, a j x) - (∑' j, c j x) = f x
    rw [← (Summable.of_norm_bounded hc (fun j => ha j x)).tsum_sub
      (Summable.of_norm_bounded hc (fun j => Hc j x))]
    refine (tsum_congr fun j => ?_).trans (series f hf hp hc x).tsum_eq
    dsimp [a,c]
    rw [← mul_sub,identity]
  refine ⟨period f, fun x => (H x).differentiableAt,fun x => (K x).differentiableAt,?_,eq⟩
  have e2 : deriv (deriv (sol f)) = sol f - f := by
    funext x
    simp only [Pi.sub_apply, ← eq x]
    abel
  rw [e2]
  exact (continuous_iff_continuousAt.mpr fun x => (H x).continuousAt).sub hf

lemma only {f u v : ℝ → ℂ} (hu : Solves f u) (hv : Solves f v) : u = v := by
  have d : deriv (u-v) = deriv u - deriv v :=
    funext fun x => deriv_sub (hu.2.1 x) (hv.2.1 x)
  apply sub_eq_zero.mp
  apply Unique.zero _ (hu.2.1.sub hv.2.1)
  · rw [d]
    exact hu.2.2.1.sub hv.2.2.1
  · intro x
    rw [d,deriv_sub (hu.2.2.1 x) (hv.2.2.1 x),Pi.sub_apply]
    linear_combination hv.2.2.2.2 x - hu.2.2.2.2 x
  · exact fun x => by simp only [Pi.sub_apply,hu.1 x,hv.1 x]

theorem certificate (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) :
    Solves f (sol f) ∧ (∀ v, Solves f v → v = sol f) ∧
    ∀ x, ‖sol f x - approxGrid n f x‖ ≤
      2 * ∑' j : ℤ, if (n:ℤ) < |j| then ‖coeff f j‖ else 0 := by
  have h := solve f hf hp hc
  exact ⟨h,fun _ hv => only hv h,fun x =>
    Tail.bound n f hf hp hc (fun j => weight j x) (fun j => (bound j x).1)⟩

end
end Arche.Lessons.Astra.AnaGridComputation2.Equation
