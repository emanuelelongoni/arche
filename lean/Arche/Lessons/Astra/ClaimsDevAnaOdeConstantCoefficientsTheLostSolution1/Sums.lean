import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Sums
open Polynomial Finset
noncomputable section

-- The shift formula stops at degree d when the next difference vanishes.
lemma newton {R : Type*} [AddCommGroup R] (a : ℕ → R) (d : ℕ)
    (zero : (fwdDiff 1)^[d+1] a = 0) (n : ℕ) :
    a n = ∑ k ∈ range (d+1), n.choose k • (fwdDiff 1)^[k] a 0 := by
  have ex := shift_eq_sum_fwdDiff_iter 1 a n 0
  simp only [smul_eq_mul,mul_one,zero_add] at ex
  rw [ex]
  rcases le_total (d+1) (n+1) with h|h
  · symm
    refine sum_subset (range_mono h) fun k _ hk => ?_
    have le : d+1 ≤ k := Nat.le_of_not_gt (fun e => hk (mem_range.mpr e))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm (d+1), Function.iterate_add_apply,zero]
    have z : (fwdDiff 1)^[j] (0 : ℕ → R) = 0 :=
      Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → R) = 0 by ext; simp [fwdDiff]) j
    simp [z]
  · refine sum_subset (range_mono h) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_smul]

def squares (n : ℕ) : ℤ := ∑ k ∈ range (n+1), (k:ℤ)^2

lemma first (n : ℕ) : fwdDiff 1 squares n = (n+1 : ℤ)^2 := by
  simp [squares, fwdDiff,sum_range_succ]

lemma fourth : (fwdDiff 1)^[4] squares = 0 := by
  funext n
  change fwdDiff 1 (fwdDiff 1 (fwdDiff 1 (fwdDiff 1 squares))) n = 0
  have h : fwdDiff 1 squares = (fun i : ℕ => (i+1 : ℤ)^2) := funext first
  rw [h]
  simp [fwdDiff]
  ring

lemma binomial (n : ℕ) :
    (∑ k ∈ range (n+1), k^2) = n.choose 1 + 3*n.choose 2 + 2*n.choose 3 := by
  have h := newton squares 3 fourth n
  have c : squares 0 = 0 := by decide
  have e : (fwdDiff 1)^[1] squares 0 = 1 := by decide
  have f : (fwdDiff 1)^[2] squares 0 = 3 := by decide
  have g : (fwdDiff 1)^[3] squares 0 = 2 := by decide
  simp only [sum_range_succ,sum_range_zero,Function.iterate_zero_apply,c,e,f,g,
    nsmul_eq_mul,mul_zero,zero_add,mul_one] at h
  rw [mul_comm _ (3:ℤ),mul_comm _ (2:ℤ)] at h
  unfold squares at h
  exact_mod_cast h

lemma six (n : ℕ) : (∑ k ∈ range (n+1), k^2)*6 = n*(n+1)*(2*n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih]
      ring

lemma closed_form (n : ℕ) : (∑ k ∈ range (n+1), k^2) = n*(n+1)*(2*n+1)/6 := by
  rw [← six n, Nat.mul_div_cancel _ (by decide)]

def partialSums (p : ℂ[X]) (n : ℕ) := ∑ k ∈ range (n+1), p.eval (k:ℂ)

lemma restrictDiff (p : ℂ[X]) (k n : ℕ) :
    (fwdDiff 1)^[k] (fun i : ℕ => p.eval (i:ℂ)) n =
    (fwdDiff (1:ℂ))^[k] p.eval (n:ℂ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply',fwdDiff,ih]

lemma sumDiff (p : ℂ[X]) (k n : ℕ) :
    (fwdDiff 1)^[k+1] (partialSums p) n = (fwdDiff (1:ℂ))^[k] p.eval ((n+1 : ℕ) : ℂ) := by
  have step : fwdDiff 1 (partialSums p) = (fun i : ℕ => p.eval ((i+1 : ℕ) : ℂ)) := by
    ext1 i
    simp [fwdDiff,partialSums,sum_range_succ]
  rw [Function.iterate_succ_apply,step,← restrictDiff]
  exact fwdDiff_iter_comp_add 1 (fun i : ℕ => p.eval (i:ℂ)) 1 k n

lemma sums (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ q : ℂ[X], q.natDegree = p.natDegree+1 ∧ ∀ n : ℕ, q.eval (n:ℂ) = partialSums p n := by
  let d := p.natDegree + 1
  let a := partialSums p
  have z : (fwdDiff 1)^[d+1] a = 0 := by
    funext n
    rw [show a = partialSums p from rfl,sumDiff]
    unfold d
    rw [p.fwdDiff_iter_degree_add_one_eq_zero]; rfl
  let q : ℂ[X] := ∑ k ∈ range (d+1), C ((fwdDiff 1)^[k] a 0) * preHilbertPoly ℂ k k
  have small : q.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_mul_le.trans (by simp [natDegree_preHilbertPoly]; exact Nat.le_of_lt_succ (mem_range.mp hk)))
  have eq (n : ℕ) : q.eval (n:ℂ) = a n := by
    rw [newton a d z n]
    unfold q
    rw [eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, preHilbertPoly_eq_choose_add_sub ℂ k (Nat.le_add_left k n),
      Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]
  refine ⟨q, le_antisymm small (le_of_not_gt ?_),eq⟩
  intro small'
  have nz : (fwdDiff 1)^[d] a 0 ≠ 0 := by
    unfold a d
    rw [sumDiff,p.fwdDiff_iter_degree_eq_factorial]
    simp [hp, Nat.factorial_ne_zero]
  apply nz
  rw [show a = fun n : ℕ => q.eval (n:ℂ) from (funext eq).symm,restrictDiff,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt small']
  rfl

theorem certificate :
    (∀ n, fwdDiff 1 squares n = (n+1:ℤ)^2) ∧ (fwdDiff 1)^[4] squares = 0 ∧
    (∀ n : ℕ, (∑ k ∈ range (n+1), k^2) = n.choose 1 + 3*n.choose 2 + 2*n.choose 3 ∧
       n.choose 1 + 3*n.choose 2 + 2*n.choose 3 = n*(n+1)*(2*n+1)/6 ∧
       (∑ k ∈ range (n+1), k^2)*6 = n*(n+1)*(2*n+1)) ∧
    ∀ p : ℂ[X], p ≠ 0 → ∃ q : ℂ[X], q.natDegree = p.natDegree+1 ∧
      ∀ n : ℕ, q.eval (n:ℂ) = ∑ k ∈ range (n+1), p.eval (k:ℂ) :=
  ⟨first,fourth,fun n => ⟨binomial n,(binomial n).symm.trans (closed_form n),six n⟩,sums⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Sums
