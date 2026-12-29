import Arche.Lessons.FourierPointwise.RieszProducts

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Shares
open Arche.Lessons.FourierPointwise RieszProducts Shared
open scoped Real
noncomputable section

def product (x : ℝ) : ℂ :=
  ↑((1 + Real.cos (2*π*x))*(1 + Real.cos (6*π*x))*(1 + Real.cos (18*π*x)))
def lam : Fin 3 → ℤ := ![1,3,9]

lemma expression : product = fun x => (R lam (fun _ => 1) x : ℂ) := by
  funext x
  have h (n : ℤ) : (wave n x).re = Real.cos (2 * π * n * x) := by
    rw [wave, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 2
    ring
  unfold product R
  rw [Fin.prod_univ_three]
  simp only [one_mul, h]
  norm_num [lam]
  ring_nf

lemma coefficient (d : Fin 3 → ℤ) (hd : d ∈ E 3) :
    coeff product (freq lam d) = ∏ k, fac 1 (d k) := by
  rw [expression]
  refine coeff_freq (lam := lam) (by decide) (M := 3) le_rfl ?_ (fun _ => 1) hd
  intro i j e
  fin_cases i <;> fin_cases j <;> norm_num [lam] at *

theorem certificate :
    coeff product 9 = 1/2 ∧ coeff product 4 = 1/4 ∧
    coeff product 5 = 1/8 ∧ coeff product 14 = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 9 = freq lam ![0,0,1] by decide,coefficient _ (mem_E.mpr (by decide))]
    norm_num [Fin.prod_univ_three,fac]
  · rw [show 4 = freq lam ![1,1,0] by decide,coefficient _ (mem_E.mpr (by decide))]
    norm_num [Fin.prod_univ_three,fac]
  · rw [show 5 = freq lam ![-1,-1,1] by decide,coefficient _ (mem_E.mpr (by decide))]
    norm_num [Fin.prod_univ_three,fac]
  · rw [expression,coeff_R]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases eq : freq lam d = 14
    · exfalso
      have neg : freq lam d ≠ 14 := by
        have h0 := abs_E hd 0
        have h1 := abs_E hd 1
        have h2 := abs_E hd 2
        norm_num [freq,lam,Fin.sum_univ_three]
        linarith [le_abs_self (d 0),le_abs_self (d 1),le_abs_self (d 2)]
      exact neg eq
    simp [eq]
end
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Shares
