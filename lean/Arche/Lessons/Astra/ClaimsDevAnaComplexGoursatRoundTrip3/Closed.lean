import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip3.Closed

open scoped ComplexConjugate
open Complex

noncomputable def integral {n : ℕ} (p : Fin n → ℂ) : ℂ :=
  ∑ j, ∫ t in (0:ℝ)..1, conj (p j + t • (p (finRotate n j) - p j)) *
    (p (finRotate n j) - p j)

noncomputable def area {n : ℕ} (p : Fin n → ℂ) : ℝ :=
  (∑ j, ((p j).re * (p (finRotate n j)).im - (p j).im * (p (finRotate n j)).re)) / 2

noncomputable def examplePath : Fin 6 → ℂ :=
  ![-5/2 + 3*I/2, -5/2 - 3*I/2, -1 - 3*I/2, 2 + 3*I/2, 7/2 + 3*I/2, 7/2 - 3*I/2]

lemma cancellation : area examplePath = 0 := by
  norm_num [area, Fin.sum_univ_succ, examplePath, finRotate_apply, Fin.reduceFinMk,
    Complex.div_re, Complex.div_im, Complex.normSq_apply]



lemma edge (a b : ℂ) :
    (∫ t in (0:ℝ)..1, conj (a + t • (b-a)) * (b-a)) =
      (conj b * b - conj a * a)/2 + Complex.I * ((conj a * b).im : ℂ) := by
  have lin (t : ℝ) : conj (a + t • (b-a)) * (b-a) =
      conj a * (b-a) + t • (conj (b-a) * (b-a)) := by
    simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, add_mul, mul_assoc]
  simp_rw [lin]
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => conj a * (b-a))
      (g := fun t : ℝ => t • (conj (b-a) * (b-a)))
      (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const, integral_id]
  norm_num [Complex.real_smul]
  apply Complex.ext <;> simp <;> ring


theorem certificate :
    (∀ (n : ℕ) (_ : 2 ≤ n) (p : Fin n → ℂ),
      integral p = I * ((∑ j, (conj (p j) * p (finRotate n j)).im : ℝ) : ℂ) ∧
      integral p = 2 * I * area p) ∧
    area examplePath = 0 := by
  refine ⟨?_, cancellation⟩
  intro n _ p
  have h : integral p = I * ((∑ j, (conj (p j) * p (finRotate n j)).im : ℝ) : ℂ) := by
    unfold integral
    simp_rw [edge]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate n) (fun i => conj (p i) * p i), sub_self, zero_div, zero_add,
      Complex.ofReal_sum, Finset.mul_sum]
  refine ⟨h, ?_⟩
  rw [h, area, Complex.ofReal_div, Complex.ofReal_ofNat]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, ← sub_eq_add_neg]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip3.Closed
