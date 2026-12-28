import Arche.Lessons.FourierPointwise.RieszProducts

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Digits
open Arche.Lessons.FourierPointwise RieszProducts Shared
open scoped Real
noncomputable section

def lam : Fin 3 → ℤ := ![1,3,9]
def f (x : ℝ) : ℂ := ↑((1 + Real.cos (2*π*x)) * (1 + Real.cos (6*π*x)) *
  (1 + Real.cos (18*π*x)))

lemma cosine (n : ℤ) (x : ℝ) : (wave n x).re = Real.cos (2*π*n*x) := by
  unfold wave
  rw [show 2*(π:ℂ)*Complex.I*n*x = ↑(2*π*n*x : ℝ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma product : f = fun x => (R lam (fun _ => 1) x : ℂ) := by
  funext x
  simp [f,R,Fin.prod_univ_succ,lam,cosine]
  ring_nf

lemma bound (d : Fin 3 → ℤ) (h : d ∈ E 3) : |freq lam d| ≤ 13 := by
  have a := abs_E h 0
  have b := abs_E h 1
  have c := abs_E h 2
  simp [freq,lam,Fin.sum_univ_succ]
  simp only [abs_le] at *
  omega

lemma step (i j : Fin 3) (h : (i:ℕ)+1 = j) : (3:ℝ) * lam i ≤ lam j := by
  fin_cases i <;> fin_cases j <;> norm_num [lam] at *

lemma pos (i : Fin 3) : 1 ≤ lam i := by fin_cases i <;> norm_num [lam]

lemma factor {d : ℤ} (h : d = -1 ∨ d = 0 ∨ d = 1) :
    fac 1 d = ((2:ℂ)^d.natAbs)⁻¹ := by
  rcases h with rfl|rfl|rfl <;> norm_num [fac,one_div]

theorem certificate :
    (∀ n : ℤ, |n| ≤ 13 → ∃! d : Fin 3 → ℤ, d ∈ E 3 ∧ freq lam d = n) ∧
    (∀ d ∈ E 3, coeff f (freq lam d) =
      ((2:ℂ)^((d 0).natAbs + (d 1).natAbs + (d 2).natAbs))⁻¹) ∧
    (∀ n : ℤ, 13 < |n| → coeff f n = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [abs_le] at hn
    let c := (n+4)/9
    let b := (n-9*c+1)/3
    let a := n-9*c-3*b
    let d : Fin 3 → ℤ := ![a,b,c]
    have hd : d ∈ E 3 := by
      apply mem_E.mpr
      intro i
      fin_cases i <;> simp [d,a,b,c] <;> omega
    have eq : freq lam d = n := by
      simp [freq,Fin.sum_univ_succ,lam,d,a]; ring
    exact ⟨d, ⟨hd,eq⟩, fun _ h => RieszProducts.unique pos le_rfl step h.1 hd (h.2.trans eq.symm)⟩
  · intro d h
    rw [product,coeff_freq pos le_rfl step _ h]
    simp only [Fin.prod_univ_succ, factor (mem_E.mp h _),pow_add,mul_inv_rev]
    ring_nf
    exact mul_right_comm _ _ _
  · intro n hn
    rw [product,coeff_R]
    apply Finset.sum_eq_zero
    intro d hd
    split
    · next h => exact False.elim (hn.not_ge (h ▸ bound d hd))
    · rfl

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Digits
