import Mathlib

namespace Arche.Lessons.CountingAlgebra.Nullstellensatz
open Finset MvPolynomial
variable {F : Type*} [Field F] [DecidableEq F]

open Polynomial in
private lemma moment (s : Finset F) (t j : ℕ) (hs : #s = t+1) (hj : j ≤ t) :
    (∑ x ∈ s, x^j / ∏ y ∈ s.erase x, (x-y)) = if j = t then 1 else 0 := by
  have hd : (Polynomial.X ^ j : Polynomial F).degree < #s := by
    rw [degree_X_pow, hs]; exact_mod_cast Nat.lt_succ_of_le hj
  have inj : Set.InjOn (id : F → F) s := Set.injOn_id _
  have h := congrArg (fun p : Polynomial F => p.coeff (#s-1)) (Lagrange.eq_interpolate inj hd)
  have basis (i : F) (hi : i ∈ s) : (Lagrange.basis s id i).coeff (#s-1) =
      (∏ y ∈ s.erase i, (i-y))⁻¹ := by
    rw [← Lagrange.natDegree_basis inj hi, ← Polynomial.leadingCoeff]
    exact Lagrange.leadingCoeff_basis inj hi
  simp only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul] at h
  have rhs := sum_congr (s₁ := s) (s₂ := s) rfl fun i hi =>
    congrArg (fun z => (Polynomial.X ^ j : Polynomial F).eval (id i) * z) (basis i hi)
  simpa [hs, Polynomial.coeff_X_pow, eq_comm, div_eq_mul_inv] using (h.trans rhs).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- comb.algebraic.nullstellensatz.proof. Interpolation moments isolate the target exponent. -/
theorem grid (p : MvPolynomial ι F) (t : ι →₀ ℕ) (s : ι → Finset F)
    (hs : ∀ i, #(s i) = t i + 1) (hd : p.totalDegree ≤ ∑ i, t i) :
    p.coeff t = (∑ x ∈ Fintype.piFinset s, eval x p /
      ∏ i, ∏ y ∈ (s i).erase (x i), (x i-y)) ∧
    (p.coeff t ≠ 0 → ∃ x ∈ Fintype.piFinset s, eval x p ≠ 0) := by
  suffices h : p.coeff t = (∑ x ∈ Fintype.piFinset s, eval x p /
      ∏ i, ∏ y ∈ (s i).erase (x i), (x i-y)) by
    refine ⟨h, fun hn => ?_⟩
    by_contra! hz
    exact hn (h.trans (sum_eq_zero fun x hx => by rw [hz x hx, zero_div]))
  simp_rw [eval_eq', sum_div]
  rw [sum_comm]
  symm
  have term (j : ι →₀ ℕ) :
      (∑ x ∈ Fintype.piFinset s, p.coeff j * (∏ i, x i ^ j i) /
        ∏ i, ∏ y ∈ (s i).erase (x i), (x i-y)) =
      p.coeff j * ∏ i, ∑ u ∈ s i, u ^ j i / ∏ y ∈ (s i).erase u, (u-y) := by
    rw [prod_univ_sum, mul_sum]
    simp_rw [prod_div_distrib, mul_div_assoc]
  simp_rw [term]
  rw [sum_eq_single t]
  · simp [moment _ _ _ (hs _) le_rfl]
  · intro j hj ne
    have low : ∃ i, j i < t i := by
      by_contra! ge
      have h := (le_totalDegree hj).trans hd
      rw [Finsupp.sum_fintype _ _ (by simp)] at h
      apply ne
      ext i
      exact le_antisymm (le_of_not_gt fun hi => h.not_gt (sum_lt_sum (fun a _ => ge a) ⟨i, mem_univ i, hi⟩)) (ge i)
    obtain ⟨i, hi⟩ := low
    rw [prod_eq_zero (mem_univ i) (by rw [moment _ _ _ (hs i) hi.le, ite_eq_right hi.ne]), mul_zero]
  · intro ht
    simp [notMem_support_iff.mp ht]

end Arche.Lessons.CountingAlgebra.Nullstellensatz
