import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Equality
noncomputable section

open Finset
def sharp {n : ℕ} (a b : Fin n → ℝ) :=
  (∑ i, a i*b i)^2 = (∑ i, a i^2)*(∑ i, b i^2)

theorem equalOrNot :
    sharp ![1,2,3] ![-2,-4,-6] ∧ sharp ![1,2,3] ![0,0,0] ∧
    ¬ sharp ![1,2,3] ![3,2,1] ∧ sharp ![5] ![7] := by
  norm_num [sharp,Fin.sum_univ_succ]

theorem determined {I : Type*} [Fintype I] (a : I → ℝ) (h : ∑ i, a i^2 = 4) :
    ∀ b : I → ℝ, ((∑ i, b i^2) = 9 ∧ (∑ i, a i*b i) = 6) ↔
      b = fun i => 3/2 * a i := by
  intro b
  constructor
  · rintro ⟨k,e⟩
    have zero : ∑ i, (b i - 3/2*a i)^2 = 0 := by
      have identity (i : I) : (b i - 3/2*a i)^2 =
          b i^2 - 3*(a i*b i) + 9/4*a i^2 := by ring
      simp_rw [identity]
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h,k,e]
      norm_num
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero i (mem_univ _)))
  rintro rfl
  have e (i) : a i*(3/2*a i) = 3/2*a i^2 := by ring
  simp only [e,mul_pow,← mul_sum,h]
  norm_num

end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Equality
