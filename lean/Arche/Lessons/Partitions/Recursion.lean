import Mathlib
import Arche.Lessons.Partitions.Basic

import Arche.Lessons.Partitions.Pentagonal
namespace Arche.Lessons.Partitions.Recursion
noncomputable section

open PowerSeries PowerSeries.WithPiTopology
def p (n : ℕ) : ℤ := Fintype.card (Nat.Partition n)
def P := PowerSeries.mk p
def E := ∏' i : ℕ, (1-(X : ℤ⟦X⟧)^(i+1))

lemma inverse : P * E = 1 := by
  have prod := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have eq : PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) = P := by
    simp [Nat.Partition.restricted,P]
    rfl
  rw [eq] at prod
  unfold E
  rw [← prod.tprod_eq, ← prod.multipliable.tprod_mul (multipliable_one_sub_X_pow _)]
  simp only [ite_true,pow_mul]
  have term (i : ℕ) :
      (∑' j : ℕ, ((X : ℤ⟦X⟧)^(i+1))^j)*(1-X^(i+1))=1 :=
    tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  simp_rw [term]
  simp

def low (k : ℕ) := k*(3*k-1)/2
def high (k : ℕ) := k*(3*k+1)/2
def shifted (n r : ℕ) := if r ≤ n then p (n-r) else 0
def term (k : ℕ) : ℤ⟦X⟧ := C ((-1 : ℤ)^k) * (X^(low k)+X^(high k))


open Arche.Lessons.Partitions.Pentagonal TripleProduct Finset Filter

lemma stable (j m : ℕ) (h : j ≤ m) :
    coeff j (euler (X:S) m) = coeff j (euler (X:S) j) := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    unfold euler at *
    rw [prod_range_succ,mul_sub,mul_one,map_sub,coeff_mul_X_pow',ite_eq_right (by omega),sub_zero,ih]

lemma euler_eq : E = lhs := by
  ext j
  have t := (continuous_coeff ℤ j).continuousAt.tendsto.comp
    (multipliable_one_sub_X_pow ℤ).hasProd.tendsto_prod_nat
  have g : Tendsto (fun m => coeff j (euler (X:S) m)) atTop
      (nhds (coeff j (euler (X:S) j))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with m hm using (stable j m hm).symm
  rw [lhs,coeff_mk,stable j _ (by unfold cutoff; omega)]
  exact tendsto_nhds_unique t g

lemma positive (m : ℕ) : pent m = high m := by
  unfold pent high
  rw [show 3*(m:ℤ)^2+m = ↑(m*(3*m+1)) by push_cast; ring,Int.toNat_natCast]

lemma negativePart (m : ℕ) : pent (-(m:ℤ)) = low m := by
  cases m with
  | zero => simp [pent,low]
  | succ m =>
    unfold pent low
    rw [show 3*(m+1)-1=3*m+2 by omega,
      show 3*(-((m+1:ℕ):ℤ))^2 + -((m+1:ℕ):ℤ) = ↑((m+1)*(3*m+2)) by push_cast; ring,
      Int.toNat_natCast]

lemma pairTerms (m : ℕ) : series m = 1 + ∑ j ∈ range m, term (j+1) := by
  induction m with
  | zero => simp [series,pent]
  | succ m ih =>
    rw [sum_range_succ,← add_assoc,← ih]
    unfold series
    rw [show m+1+(m+1)+1 = (m+m+1+1)+1 by omega,sum_range_succ,sum_range_succ']
    have shift (i : ℕ) : ((i+1:ℕ):ℤ)-(↑(m+1:ℕ):ℤ) = (i:ℤ)-m := by omega
    simp only [shift,Nat.cast_zero,zero_sub,Int.natAbs_neg,Int.natAbs_natCast,
      show (↑(m+m+1:ℕ):ℤ)-↑m = ↑(m+1:ℕ) by omega,
      negativePart,positive,term,map_pow,map_neg,map_one]
    ring

lemma paired : HasSum (fun j => term (j+1)) (E-1) := by
  rw [hasSum_iff_hasSum_coeff]
  intro n
  rw [euler_eq,byJacobi,map_sub,rhs,coeff_mk,pairTerms,map_add,map_sum,add_sub_cancel_left]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [mem_range] at hj
  unfold cutoff at hj
  have lo : n < low (j+1) := by
    unfold low
    rw [show 3*(j+1)-1=3*j+2 by omega]
    nlinarith [Nat.div_add_mod ((j+1)*(3*j+2)) 2, Nat.mod_lt ((j+1)*(3*j+2)) (by decide : 0<2)]
  have hi : n < high (j+1) := lo.trans_le (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega)))
  rw [term,coeff_C_mul]
  simp [coeff_X_pow,lo.ne,hi.ne]
/-- comb.partitions.recursion.proof, with the paired pentagonal expansion. -/
theorem recursion
    (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun j : ℕ => (-1 : ℤ)^(j+1+1) *
      (shifted n (low (j+1)) + shifted n (high (j+1)))) (p n) := by
  have multiplied := paired.mul_left P
  rw [mul_sub,inverse,mul_one] at multiplied
  have extract := (multiplied.map (coeff n) (continuous_coeff ℤ n)).neg
  have c : -(coeff n (1-P)) = p n := by
    simp [coeff_one,P,show n ≠ 0 by omega]
  rw [c] at extract
  convert extract using 1
  funext j
  simp only [Function.comp_apply,term]
  rw [mul_left_comm P,coeff_C_mul,mul_add P,map_add,coeff_mul_X_pow',coeff_mul_X_pow']
  simp only [shifted,P,coeff_mk]
  ring
