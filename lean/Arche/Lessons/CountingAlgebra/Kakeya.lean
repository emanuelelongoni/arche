import Mathlib
import Arche.Lessons.CountingAlgebra.FewZeros

namespace Arche.Lessons.CountingAlgebra.Kakeya
open Finset MvPolynomial
variable {F : Type*} [Field F] {n : ℕ}

private lemma vanish (E : Finset (Fin n → F)) (r : ℕ) (h : #E < (r+n).choose n) :
    ∃ p : MvPolynomial (Fin n) F, p ≠ 0 ∧ p.totalDegree ≤ r ∧ ∀ x ∈ E, eval x p = 0 := by
  classical
  let L (i : ℕ) := (univ : Finset (Fin n)).finsuppAntidiag i
  let U := (range (r+1)).biUnion L
  have dis : (↑(range (r+1)) : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy => ne
      ((mem_finsuppAntidiag.mp hx).1.symm.trans (mem_finsuppAntidiag.mp hy).1)
  have size : #U = (r+n).choose n := by
    rw [card_biUnion dis]
    simp [L,card_finsuppAntidiag_nat_eq_multichoose,Nat.sum_range_multichoose]
  let B : (U → F) →ₗ[F] MvPolynomial (Fin n) F :=
    ∑ i : U, (monomial i.val).comp (LinearMap.proj i)
  have form (c : U → F) : B c = ∑ i : U, monomial i.val (c i) := by
    simp [B,LinearMap.sum_apply]
  have inj : Function.Injective B := by
    intro c d e
    funext j
    have H := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff j.val) e
    simpa [form,coeff_sum,coeff_monomial,Subtype.val_inj] using H
  let A : (U → F) →ₗ[F] (E → F) := LinearMap.pi fun x =>
    ((aeval x.val : MvPolynomial (Fin n) F →ₐ[F] F).toLinearMap.comp B)
  have hn : ¬Function.Injective A := by
    intro ha
    have H := LinearMap.finrank_le_finrank_of_injective ha
    simp [size] at H
    omega
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨c,hc,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨B c,fun e => ne (inj (e.trans (map_zero B).symm)),?_,?_⟩
  · rw [form]
    apply totalDegree_finsetSum_le
    intro i _
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp i.property
    apply (totalDegree_monomial_le ..).trans
    have H := (mem_finsuppAntidiag'.mp hij).1
    exact H.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))
  · intro x hx
    have H := congrFun (LinearMap.mem_ker.mp hc) ⟨x,hx⟩
    simpa [A,aeval_eq_eval] using H

open Polynomial in
private lemma topProduct (P : Fin n → Polynomial F) (e : Fin n →₀ ℕ)
    (hd : ∀ i, (P i).natDegree ≤ 1) (U : Finset (Fin n)) :
    (∏ i ∈ U, P i ^ e i).natDegree ≤ ∑ i ∈ U, e i ∧
    (∏ i ∈ U, P i ^ e i).coeff (∑ i ∈ U, e i) = ∏ i ∈ U, (P i).coeff 1 ^ e i := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [prod_insert ha,sum_insert ha,prod_insert ha]
    have h : (P a ^ e a).natDegree ≤ e a := by
      rw [natDegree_pow]; simpa using Nat.mul_le_mul_left (e a) (hd a)
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add h ih.1),?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h ih.1, ih.2]
    have H : (P a ^ e a).coeff (e a * 1) = (P a).coeff 1 ^ e a :=
      coeff_pow_of_natDegree_le (hd a)
    simpa using congrArg (fun b => b * ∏ i ∈ U, (P i).coeff 1 ^ e i) H

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma direction (p : MvPolynomial (Fin n) F) (a b : Fin n → F)
    (h : ∀ t : F, eval (a+t • b) p = 0) (hd : p.totalDegree < Fintype.card F) :
    eval b (homogeneousComponent p.totalDegree p) = 0 := by
  let L (i : Fin n) := Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)
  have hl (i) : (L i).natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le .. |>.trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le).trans (by simp)))
  let R (e : Fin n →₀ ℕ) := Polynomial.C (p.coeff e) * ∏ i, L i ^ e i
  have term (e : Fin n →₀ ℕ) :
      (R e).natDegree ≤ e.degree ∧
      (R e).coeff e.degree = p.coeff e * ∏ i, b i ^ e i := by
    have H := topProduct L e hl univ
    rw [Finsupp.degree_eq_sum]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans H.1, ?_⟩
    unfold R
    rw [Polynomial.coeff_C_mul,H.2]
    simp [L]
  let P := ∑ e ∈ p.support, R e
  have deg : P.natDegree ≤ p.totalDegree :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
      (term e).1.trans (le_totalDegree he)
  have roots (t : F) : P.eval t = 0 := by
    rw [← h t,eval_eq']
    simp [P,R,L,Polynomial.eval_finsetSum,Polynomial.eval_prod,mul_comm t]
  have zero : P = 0 := Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card P roots
    (by simpa using deg.trans_lt hd)
  rw [eval_eq',support_homogeneousComponent,sum_filter]
  calc
    _ = P.coeff p.totalDegree := by
      unfold P
      rw [Polynomial.finsetSum_coeff]
      apply sum_congr rfl
      intro e he
      simp only [coeff_homogeneousComponent]
      split
      next eq => rw [← eq]; exact (term e).2.symm
      next ne =>
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt ((term e).1.trans_lt
          (lt_of_le_of_ne (le_totalDegree he) ne))).symm
    _ = 0 := by simp [zero]

/-- comb.algebraic.kakeya.proof. Vanishing polynomial, line restrictions, then the grid bound. -/
theorem kakeya (hn : 1 ≤ n) (E : Finset (Fin n → F))
    (lines : ∀ b : Fin n → F, b ≠ 0 → ∃ a, ∀ t : F, a+t • b ∈ E) :
    (Fintype.card F+n-1).choose n ≤ #E ∧
    Fintype.card F ^ n ≤ n.factorial * (Fintype.card F+n-1).choose n := by
  let q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  refine ⟨?_,by rw [← Nat.ascFactorial_eq_factorial_mul_choose']; exact Nat.pow_succ_le_ascFactorial ..⟩
  by_contra! h
  obtain ⟨p,hp,hd,hz⟩ := vanish E (q-1) (by rwa [show q-1+n = Fintype.card F+n-1 by unfold q at *; omega])
  let g := homogeneousComponent p.totalDegree p
  have hg : g ≠ 0 := by
    obtain ⟨e,he,eq⟩ := Finset.exists_mem_eq_sup p.support
      (show p.support.Nonempty from support_nonempty.mpr hp)
      (fun e => e.sum fun _ v => v)
    have H : e.degree = p.totalDegree := eq.symm
    intro z
    have H' := mem_support_iff.mp he
    apply H'
    simpa [g,coeff_homogeneousComponent,H] using
      congrArg (fun r : MvPolynomial (Fin n) F => r.coeff e) z
  have dg : g.totalDegree ≤ p.totalDegree := totalDegree_le_of_support_subset
    (by rw [show g = homogeneousComponent p.totalDegree p from rfl,support_homogeneousComponent]
        exact filter_subset ..)
  have small : p.totalDegree < q := by omega
  have pos : p.totalDegree ≠ 0 := by
    obtain ⟨a,ha⟩ := lines 1 (fun e => one_ne_zero (congrFun e ⟨0,hn⟩))
    intro he
    have H := hz _ (ha 0)
    have eq := totalDegree_eq_zero_iff_eq_C.mp he
    rw [eq,eval_C] at H
    exact hp (eq.trans (by rw [H,map_zero]))
  have all (b : Fin n → F) : eval b g = 0 := by
    by_cases hb : b = 0
    · rw [hb,eval_zero,constantCoeff_eq]
      simp [g,coeff_homogeneousComponent,Ne.symm pos]
    obtain ⟨a,ha⟩ := lines b hb
    exact direction p a b (fun t => hz _ (ha t)) small
  have H := FewZeros.few hn univ univ_nonempty g hg
  simp [all] at H
  have hh : q^n ≤ g.totalDegree * q^(n-1) := H
  have eq : q^n = q * q^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hn]
  rw [eq] at hh
  exact (dg.trans_lt small).not_ge (Nat.le_of_mul_le_mul_right hh (pow_pos hq _))

end Arche.Lessons.CountingAlgebra.Kakeya
