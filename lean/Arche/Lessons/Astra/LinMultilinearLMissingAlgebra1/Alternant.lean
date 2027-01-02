import Arche.Lessons.TableauxAndPaths.JacobiTrudi
import Arche.Lessons.Symmetric.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Alternant

open Finset MvPolynomial TableauxAndPaths TableauxAndPaths.JacobiTrudiGrid
open Arche.Lessons.Symmetric.Cauchy

noncomputable section

variable (K : Type) [Field K] {m : ℕ}

local notation "R" => MvPolynomial (Fin m) K

/-- Coefficient r is (-1)^r times the elementary symmetric polynomial omitting i. -/
private def omitVar (i : Fin m) : Polynomial R :=
  ∏ j ∈ univ.erase i, (1 - Polynomial.C (X j) * Polynomial.X)

private lemma high (i : Fin m) {r : ℕ} (hr : m ≤ r) : (omitVar K i).coeff r = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h : (omitVar K i).natDegree ≤ ∑ _j ∈ univ.erase i, 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun j _ => ?_)
    compute_degree
  simp at h
  have := i.isLt
  omega

private lemma series (i : Fin m) :
    (omitVar K i : PowerSeries R) * PowerSeries.mk (hsymm (Fin m) K) =
      PowerSeries.mk fun r => (X i : R)^r := by
  have e : (omitVar K i : PowerSeries R) =
      ∏ j ∈ univ.erase i, (1 - PowerSeries.C (X j : R) * PowerSeries.X) := by
    rw [omitVar, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp
  rw [mul_comm, TauCeti.mk_hsymm_eq_prod_mk_pow, ← mul_prod_erase univ _ (mem_univ i),
    e, mul_assoc, ← prod_mul_distrib]
  simp only [TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, prod_const_one, mul_one]

private lemma expansion (i : Fin m) (a : ℕ) :
    (X i : R)^a = ∑ r ∈ range m, (omitVar K i).coeff r * complete K m ((a : ℤ) - r) := by
  have h := congrArg (PowerSeries.coeff a) (series K i)
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk] at h
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h
  rw [← h]
  calc
    _ = ∑ r ∈ range (max (a+1) m), (omitVar K i).coeff r * complete K m ((a : ℤ) - r) := by
      refine sum_subset_zero_on_sdiff (range_mono (le_max_left _ _)) ?_ ?_
      · intro r hr
        simp only [mem_sdiff, mem_range] at hr
        rw [complete, ite_eq_left (by omega), mul_zero]
      · intro r hr
        rw [mem_range] at hr
        rw [complete, ite_eq_right (by omega), show ((a : ℤ) - r).toNat = a - r by omega]
    _ = _ := by
      symm
      refine sum_subset (range_mono (le_max_right _ _)) ?_
      intro r _ hr
      rw [high K i (not_lt.mp (mt mem_range.mpr hr)), zero_mul]

private def E (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) K) :=
  .of fun i j => (omitVar K i).coeff (delta j)

private lemma factor (b : Fin m → ℕ) :
    (Matrix.of fun i j : Fin m => (X i : R) ^ (b j + delta j)) =
      E K m * Matrix.of fun l j : Fin m => complete K m ((b j : ℤ) - j + l) := by
  ext i j : 1
  rw [Matrix.mul_apply, Matrix.of_apply, expansion, ← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun l _ => ?_
  simp only [E, Matrix.of_apply, Fin.revPerm_apply, delta, Fin.val_rev]
  congr 2
  omega

private lemma detE (m : ℕ) :
    (E K m).det = diff (fun i : Fin m => (X i : MvPolynomial (Fin m) K)) := by
  let H := Matrix.of fun l j : Fin m => complete K m ((0 : ℤ) - j + l)
  have hd : H.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ fun l j (h : l < j) => ?_]
    · exact prod_eq_one fun l _ => by simp [H, complete_zero]
    · change complete K m ((0 : ℤ) - j + l) = 0
      have : l.val < j.val := h
      exact ite_eq_left (by omega)
  have h := congrArg Matrix.det (factor K (fun _ : Fin m => 0))
  simp only [zero_add, Nat.cast_zero, Matrix.det_mul] at h
  rw [hd, mul_one] at h
  rw [← h, ← Matrix.det_transpose, Matrix.det_apply', diff_sum]
  rfl

theorem certificate (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 1 ≤ m)
    (a : YoungDiagram) (ha : a.rowLens.length ≤ m) :
    (Matrix.of fun i j : Fin m => (X i : MvPolynomial (Fin m) K) ^
      (a.rowLen j + (m - 1 - j.val))).det =
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin m) K)) *
      SchurDefinition.schur K a m := by
  simp_rw [← delta_eq]
  rw [factor K (fun j : Fin m => a.rowLen j), Matrix.det_mul, detE,
    JacobiTrudi.jacobi_trudi K a m m hm ha]
  rfl

end
end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Alternant
