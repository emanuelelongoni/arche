import Mathlib

open MeasureTheory Real
namespace Arche.Lessons.Pde.HeatKernel

noncomputable def factor (t s : ℝ) : ℝ :=
  (√(4 * π * t))⁻¹ * exp (-(1 / (4 * t)) * s ^ 2)

lemma factor_mass {t : ℝ} (ht : 0 < t) : (∫ s, factor t s) = 1 := by
  unfold factor
  rw [integral_const_mul, integral_gaussian, one_div, div_inv_eq_mul, show π * (4 * t) = 4 * π * t by ring]
  exact inv_mul_cancel₀ (by positivity)

/-- ana.pde.heat-kernel.proof, Step 1, normalization in product coordinates. -/
theorem mass (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x : Fin n → ℝ, ∏ i, factor t (x i)) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ) (fun _ => factor t)]
  simp [factor_mass ht]

noncomputable section

def coeff (t s : ℝ) := s^2 / (4*t^2) - 1/(2*t)

lemma timeFactor {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun r => factor r s) (coeff t s * factor t s) t := by
  have P : 0 < 4 * π * t := by positivity
  have H := ((hasDerivAt_id' t).const_mul (4 * π)).sqrt P.ne'
  have A := H.inv (Real.sqrt_pos.mpr P).ne'
  have B := (((((hasDerivAt_id' t).const_mul 4).inv (by positivity)).neg).mul_const (s^2)).exp
  unfold factor coeff
  simp only [one_div]
  convert A.mul B using 1
  simp only [Pi.inv_apply, Pi.neg_apply]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (by positivity : 0 ≤ t * π * 4)]
  ring

lemma firstFactor (t s : ℝ) :
    HasDerivAt (factor t) (-(1/(2*t))*s * factor t s) s := by
  have B := (((hasDerivAt_id' s).pow 2).const_mul (-(1 / (4*t)))).exp
  convert B.const_mul (√(4*π*t))⁻¹ using 1
  all_goals simp only [factor, Pi.pow_apply]
  all_goals try rfl
  by_cases h : t = 0
  · simp [h]
  field_simp
  ring

variable {n : ℕ}

def K (t : ℝ) (x : Fin n → ℝ) := ∏ i, factor t (x i)

lemma timeProduct {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (S : Finset (Fin n)) :
    HasDerivAt (fun r => ∏ i ∈ S, factor r (x i))
      ((∑ i ∈ S, coeff t (x i)) * ∏ i ∈ S, factor t (x i)) t := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    convert (timeFactor ht (x i)).mul ih using 1
    ring

lemma coordinate (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    deriv (deriv (fun s => K t (Function.update x i s))) (x i) =
      coeff t (x i) * K t x := by
  let c := ∏ j ∈ Finset.univ.erase i, factor t (x j)
  have split (s : ℝ) : K t (Function.update x i s) = factor t s * c := by
    unfold K
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have first : deriv (fun s => K t (Function.update x i s)) =
      fun s => -(1/(2*t))*s * factor t s * c := by
    simp_rw [split]
    exact funext fun s => ((firstFactor t s).mul_const c).deriv
  have a := (hasDerivAt_id' (x i)).const_mul (-(1/(2*t)))
  have orig := split (x i)
  rw [Function.update_eq_self] at orig
  have second := ((a.mul (firstFactor t (x i))).mul_const c).deriv
  simp only [Pi.mul_apply] at second
  rw [first, second, orig]
  unfold coeff
  by_cases h : t = 0
  · simp [h]
  field_simp
  ring

/-- ana.pde.heat-kernel.proof, Step 1. The time derivative of the Gaussian
product is the sum of its pure second coordinate derivatives. -/
theorem kernelEquation {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    HasDerivAt (fun r => K r x)
      (∑ i, deriv (deriv (fun s => K t (Function.update x i s))) (x i)) t := by
  simp_rw [coordinate]
  rw [← Finset.sum_mul]
  exact timeProduct ht x Finset.univ

end
end Arche.Lessons.Pde.HeatKernel
