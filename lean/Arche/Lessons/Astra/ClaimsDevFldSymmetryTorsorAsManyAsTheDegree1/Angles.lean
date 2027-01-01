import Mathlib
import Arche.Developments.AsManyAsDegree.Claim5

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Angles
open Arche.Developments.AsManyAsDegree.Claim5
open Arche.Developments.AsManyAsDegree.Claim1 (double)
noncomputable section

def value (n k : ℕ) := 2 * Real.cos (k * (2 * Real.pi / n))
def step (x : ℝ) := x^2 - 2

theorem formula (n k : ℕ) : (value n k : ℂ) = turn n ^ k + (turn n ^ k)⁻¹ := by
  have nz : turn n ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  apply mul_right_cancel₀ nz
  rw [value, two_cos_mul, add_mul, inv_mul_cancel₀ nz, sq]

theorem reduce (n k : ℕ) (hn : 3 ≤ n) : value n (k % n) = value n k := by
  have h : IsPrimitiveRoot (turn n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have e : turn n ^ (k % n) = turn n ^ k := by
    simpa only [h.eq_orderOf.symm] using pow_mod_orderOf (turn n) k
  apply Complex.ofReal_injective
  rw [formula, formula, e]

theorem flip (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n) : value n (n-k) = value n k := by
  have h : IsPrimitiveRoot (turn n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have e : turn n ^ (n-k) = (turn n ^ k)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hk, h.pow_eq_one])
  apply Complex.ofReal_injective
  rw [formula, formula, e, inv_inv, add_comm]

theorem distinct (n : ℕ) (hn : 3 ≤ n) (i j : ℕ) (hi : i ≤ n/2) (hj : j ≤ n/2)
    (e : value n i = value n j) : i = j := by
  have hp := Real.pi_pos
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have mem (k : ℕ) (hk : k ≤ n/2) : (k : ℝ) * (2 * Real.pi / n) ∈ Set.Icc 0 Real.pi := by
    have le : (k : ℝ) * 2 ≤ n := by exact_mod_cast (by omega : k * 2 ≤ n)
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ np]
    nlinarith [mul_le_mul_of_nonneg_right le hp.le]
  have h := Real.injOn_cos (mem i hi) (mem j hj) (mul_left_cancel₀ two_ne_zero e)
  exact_mod_cast mul_right_cancel₀ (by positivity) h

theorem iter (n j : ℕ) : step^[j] (value n 1) = value n (2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, step, value, double, value, pow_succ]
    push_cast
    ring_nf

end
end Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Angles
