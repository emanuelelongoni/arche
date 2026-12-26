import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Moments
open Real Finset
noncomputable section

def Z (S : Finset ℝ) (w : ℝ → ℝ) (η : ℝ) := ∑ x ∈ S, w x * exp (η * x)

private lemma diff (S : Finset ℝ) (w : ℝ → ℝ) (η : ℝ) :
    HasDerivAt (Z S w) (Z S (fun x => x * w x) η) η := by
  unfold Z
  refine HasDerivAt.fun_sum fun x _ => ?_
  exact ((((hasDerivAt_id' η).mul_const x).exp).const_mul (w x)).congr_deriv (by ring)

theorem m2 (S : Finset ℝ) (hS : S.Nonempty) (w : ℝ → ℝ) (hw : ∀ x ∈ S, 0 < w x)
    (η : ℝ) :
    let A := fun t => log (Z S w t)
    let p := fun x => w x * exp (η * x - A η)
    let μ := ∑ x ∈ S, x * p x
    (∀ x ∈ S, 0 < p x) ∧ (∑ x ∈ S, p x) = 1 ∧ HasDerivAt A μ η ∧
      HasDerivAt (deriv A) (∑ x ∈ S, (x - μ)^2 * p x) η := by
  intro A p μ
  let v := fun x => x * w x
  let u := fun x => x * v x
  have pos (t : ℝ) : 0 < Z S w t :=
    sum_pos (fun x hx => mul_pos (hw x hx) (exp_pos _)) hS
  have prob (x : ℝ) : p x = w x * exp (η * x) / Z S w η := by
    simp only [p, A, exp_sub, exp_log (pos η), mul_div_assoc]
  have total : ∑ x ∈ S, p x = 1 := by
    simp_rw [prob]
    rw [← sum_div]
    exact div_self (pos η).ne'
  have mean : μ = Z S v η / Z S w η := by
    simp only [μ, prob, ← mul_div_assoc, ← mul_assoc, ← sum_div, v, Z]
  have second : ∑ x ∈ S, x^2 * p x = Z S u η / Z S w η := by
    simp only [prob, ← mul_div_assoc, ← mul_assoc, ← sum_div, sq, u, v, Z]
  have slope (t : ℝ) : HasDerivAt A (Z S v t / Z S w t) t :=
    (diff S w t).log (pos t).ne'
  refine ⟨fun x hx => mul_pos (hw x hx) (exp_pos _), total, (slope η).congr_deriv mean.symm, ?_⟩
  have variance : ∑ x ∈ S, (x - μ)^2 * p x = Z S u η / Z S w η - μ^2 := by
    calc
      _ = ∑ x ∈ S, (x^2 * p x - (2 * μ) * (x * p x) + μ^2 * p x) :=
        sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, total, second]
        change _ - 2 * μ * μ + μ ^ 2 * 1 = _
        ring
  rw [show deriv A = fun t => Z S v t / Z S w t from funext fun t => (slope t).deriv]
  refine ((diff S v η).fun_div (diff S w η) (pos η).ne').congr_deriv ?_
  rw [variance, mean]
  change (Z S u η * Z S w η - Z S v η * Z S v η) / Z S w η ^ 2 = _
  field_simp [(pos η).ne']
  <;> ring

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Moments
