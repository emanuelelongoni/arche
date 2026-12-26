import Arche.Lessons.FourierSeries.Isoperimetric
import Arche.Lessons.Next.CxWaves.SmoothConverse

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Shares
open Arche.Lessons.FourierSeries Smooth Arche.Lessons.Next.CxWaves.Localisation
open Arche.Lessons.Next.CxWaves.SmoothConverse (iteratedDeriv_periodic)
open scoped Real Topology ComplexConjugate
open Filter Set
noncomputable section
variable {f : ℝ → ℂ} (h : ContDiff ℝ 1 f) (hp : Function.Periodic f 1) (hu : ∀ x, ‖f x‖ = 1)

def turns (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, deriv f x / f x

include h hp hu in
lemma lifting : ∃ n : ℤ, turns f = w*n ∧
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, f t = Complex.exp (w*g t)) ∧ ∀ t, g (t+1) = g t + n := by
  have ne (t) : f t ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let u := fun x => deriv f x / f x
  have cu : Continuous u := (h.continuous_deriv le_rfl).div h.continuous ne
  have pu : Function.Periodic u 1 := by
    intro t
    have dp := iteratedDeriv_periodic hp 1 t
    simp only [iteratedDeriv_one] at dp
    simp only [u,hp t,dp]
  let G := fun t => (∫ s in (0:ℝ)..t, u s) + Complex.log (f 0)
  have dG (t) : HasDerivAt G (u t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable _ _)
      (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt).add_const _
  have dz (t) : HasDerivAt (fun x => f x * Complex.exp (-G x)) 0 t := by
    convert ((h.differentiable one_ne_zero t).hasDerivAt.mul (dG t).neg.cexp) using 1
    unfold u
    field_simp [ne t]
    ring
  have proj (t) : f t = Complex.exp (G t) := by
    have e := is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt) (fun t => (dz t).deriv) t 0
    simp only [Complex.exp_neg,show G 0 = Complex.log (f 0) by simp [G],Complex.exp_log (ne 0),
      mul_inv_cancel₀ (ne 0)] at e
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp e
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((proj 1).symm.trans ((show f 1 = f 0 by simpa using hp 0).trans (proj 0)))
  have wind : turns f = w*n := by
    simp only [G,intervalIntegral.integral_same, zero_add] at hn
    unfold turns w
    change (∫ s in (0:ℝ)..1, u s) = _
    linear_combination hn
  let g := fun t => (G t).im / (2*π)
  refine ⟨n,wind,g, ((continuous_iff_continuousAt.mpr fun t => (dG t).continuousAt).im.div_const _),?_,?_⟩
  · intro t
    have r := hu t
    rw [proj,Complex.norm_exp,Real.exp_eq_one_iff] at r
    rw [proj]
    congr 1
    unfold w g
    apply Complex.ext <;> simp [r,Complex.div_im,Complex.div_re] <;> field_simp <;> ring
  intro t
  have e : G (t+1) = G t + turns f := by
    have a := pu.intervalIntegral_add_eq t 0
    rw [zero_add] at a
    unfold G
    rw [← intervalIntegral.integral_add_adjacent_intervals (cu.intervalIntegrable 0 t)
      (cu.intervalIntegrable t (t+1)),a,add_right_comm]
    rfl
  unfold g
  rw [e,wind,w]
  simp
  field_simp

include h hp hu in
lemma series {n : ℤ} (wind : turns f = w*n) :
    HasSum (fun k => ‖coeff f k‖^2) 1 ∧
    HasSum (fun k : ℤ => (k:ℝ)*‖coeff f k‖^2) (n:ℝ) := by
  let F₀ := circle f h.continuous hp
  have hc := h.continuous_deriv le_rfl
  have pd : Function.Periodic (deriv f) 1 := fun x => by
    simpa using iteratedDeriv_periodic hp 1 x
  let F₁ := circle (deriv f) hc pd
  have d : D F₀ F₁ := fun x => (h.differentiable one_ne_zero x).hasDerivAt
  constructor
  · have e := Wirtinger.parseval F₀
    have h1 : ∀ t, ‖F₀ t‖ = 1 := by
      intro t
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
      exact hu x
    unfold Wirtinger.energy at e
    simp only [h1,one_pow] at e
    simpa [μ,F₀,a_circle] using e
  have e := Isoperimetric.cross F₀ F₁
  have integ : (∫ t, F₁ t * conj (F₀ t) ∂μ) = w*n := by
    rw [← wind, turns]
    refine (integral_circle ⟨fun t => F₁ t * conj (F₀ t),by fun_prop⟩).trans ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    change deriv f x * conj (f x) = deriv f x / f x
    have eq : f x * conj (f x) = 1 := by rw [Complex.mul_conj', hu];simp
    rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right eq]
  rw [integ] at e
  have e' : HasSum (fun k : ℤ => w * ((k:ℂ)*↑(‖coeff f k‖^2))) (w*n) := by
    convert e using 1
    ext1 k
    rw [parts d, mul_assoc (w*k), Complex.mul_conj',Complex.ofReal_pow,mul_assoc]
    simp only [F₀,a_circle]
  have u := e'.mul_left w⁻¹
  simp only [inv_mul_cancel_left₀ wn] at u
  simpa using Complex.hasSum_re u

def model (t : ℝ) := Complex.exp (w * (Real.sin (2*π*t) : ℂ))

lemma smooth_model : ContDiff ℝ 1 model ∧ Function.Periodic model 1 ∧ ∀ x, ‖model x‖ = 1 := by
  refine ⟨by unfold model; fun_prop, fun x => ?_,fun x => ?_⟩
  · simp [model,mul_add,Real.sin_add_two_pi]
  simp [model,Complex.norm_exp,w]

lemma growth (M C : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ C * Real.exp (M*t) <
    Real.exp (π * (Real.exp t - Real.exp (-t))) := by
  let t := 4*(|M|+|C|+1)
  have ht : 0 ≤ t := by unfold t;positivity
  refine ⟨t,ht,?_⟩
  rw [← lt_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  have ht1 : 4 ≤ t := by unfold t; linarith [abs_nonneg M,abs_nonneg C]
  have ht2 : M + |C| + 1 ≤ t/4 := by unfold t; linarith [le_abs_self M]
  have e2 := Real.pow_div_factorial_le_exp t ht 2
  norm_num [Nat.factorial] at e2
  have en := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have u : 0 ≤ Real.exp t - Real.exp (-t) := by linarith [Real.add_one_le_exp t]
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le u,
    mul_le_mul_of_nonneg_right ht2 ht, le_abs_self C, abs_nonneg C]

#check HasSum.tsum_eq
#check tsum_eq_sum
#check Complex.sin
#check Finset.sum_le_sum
#check Real.exp_le_one_iff
#check Complex.exp_ofReal_mul_I
