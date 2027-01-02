import Arche.Lessons.Symmetric.MurnaghanNakayama

namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Degree
open Arche.Lessons.Symmetric.MurnaghanNakayama Arche.Lessons.Symmetric.Submodule
open Arche.Lessons.Symmetric.Cauchy Arche.Lessons.Symmetric.Frobenius
open Arche.Lessons.Symmetric.CycleSums MvPolynomial

lemma degree (K : Type) [Field K] {m n : ℕ} (p : G n) (e : Fin m → ℕ)
    (ne : bracket K m p e ≠ 0) : ∑ i, e i = n + ∑ i : Fin m, (m-1-i.val) := by
  classical
  have alt : (diff (fun i : Fin m => (X i : MvPolynomial (Fin m) K))).IsHomogeneous
      (∑ i : Fin m, delta i) := by
    rw [diff_sum]
    apply IsHomogeneous.sum
    intro w _
    rw [← map_intCast (C (σ := Fin m) (R := K))]
    apply IsHomogeneous.C_mul
    rw [← Equiv.sum_comp w delta]
    exact IsHomogeneous.prod _ _ (fun i => delta (w i)) (fun i _ => isHomogeneous_X_pow _ _)
  have cyc : (sums K m p).IsHomogeneous n := by
    rw [sums,power_sums]
    apply IsHomogeneous.sum
    intro r _
    simpa using IsHomogeneous.prod Finset.univ (fun i => (X (r i) : MvPolynomial (Fin m) K))
      (fun _ => 1) (fun _ _ => isHomogeneous_X K _)
  have h : (body K m p).IsHomogeneous (n + ∑ i : Fin m, (m-1-i.val)) := by
    simpa only [body,delta_eq,add_comm n] using alt.mul cyc
  have hit : (Finsupp.equivFunOnFinite.symm e).degree = n + ∑ i : Fin m, (m-1-i.val) :=
    Classical.byContradiction fun hn => ne (h.coeff_eq_zero hn)
  rw [Finsupp.degree_eq_sum] at hit
  exact hit

end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Degree
