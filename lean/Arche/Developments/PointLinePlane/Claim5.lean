import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.PointLinePlane.Claim5

open Polynomial

/-!
Certificate for the claim `m5` of `dev.lin.invariant.flag.point-line-plane`, stated in the problem
"The primes in the list".
-/

/-- The integer matrix of the page. -/
def A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 1; 0, 1, 0]

/-- Three different complex solutions of `t^3 = t + 1` have the traces of the powers of `A` as their
sums of powers. -/
theorem sum_pow {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ 3 - x - 1 = 0) (hy : y ^ 3 - y - 1 = 0) (hz : z ^ 3 - z - 1 = 0) (k : ℕ) :
    x ^ k + y ^ k + z ^ k = ((A ^ k).trace : ℤ) := by
  have e1 : x ^ 2 + x * y + y ^ 2 = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hxy)
    linear_combination hx - hy
  have e2 : x ^ 2 + x * z + z ^ 2 = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hxz)
    linear_combination hx - hz
  have h1 : x + y + z = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hyz)
    linear_combination e1 - e2
  have h2 : x * y + y * z + z * x = -1 := by linear_combination (x + y) * h1 - e1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [Matrix.trace_one]; norm_num
    | 1, _ => simp [h1, A, Matrix.trace_fin_three]
    | 2, _ =>
      have : (A ^ 2).trace = 2 := by decide
      rw [this]
      push_cast
      linear_combination (x + y + z) * h1 - 2 * h2
    | k + 3, ih =>
      have h3 : A ^ 3 = A + 1 := by decide
      rw [pow_add A, h3, mul_add, mul_one, ← pow_succ, Matrix.trace_add]
      push_cast
      rw [← ih (k + 1) (by omega), ← ih k (by omega)]
      linear_combination x ^ k * hx + y ^ k * hy + z ^ k * hz

/-- The trace of the `p`-th power and the trace leave the same remainder modulo `p`. -/
theorem trace_pow_modEq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (p : ℕ)
    (hp : p.Prime) : (M ^ p).trace ≡ M.trace [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := ZMod.trace_pow_card (M.map (Int.castRingHom (ZMod p)))
  rw [ZMod.pow_card, ← Matrix.map_pow, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace] at h
  exact h

/-- The claim `m5`. -/
theorem certificate :
    -- `x`, `y`, `z` are the three solutions of `t^3 = t + 1`; the sum of the `p`-th powers is an
    -- integer multiple of `p`
    (∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z →
      x ^ 3 - x - 1 = 0 → y ^ 3 - y - 1 = 0 → z ^ 3 - z - 1 = 0 →
      ∀ p : ℕ, p.Prime → ∃ m : ℤ, x ^ p + y ^ p + z ^ p = ((p * m : ℤ) : ℂ)) ∧
    -- every square matrix of integers
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (p : ℕ), p.Prime →
      (M ^ p).trace ≡ M.trace [ZMOD p]) ∧
    -- modulo 23 the number 10 is a double root, and 3 is the third root
    (X ^ 3 - X - 1 : (ZMod 23)[X]) = (X - C 3) * (X - C 10) ^ 2 ∧
    (X ^ 3 - X - 1 : (ZMod 23)[X]).rootMultiplicity 10 = 2 := by
  have hfac : (X ^ 3 - X - 1 : (ZMod 23)[X]) = (X - C 3) * (X - C 10) ^ 2 := by
    have h1 : (C 3 : (ZMod 23)[X]) = 3 := rfl
    have h2 : (C 10 : (ZMod 23)[X]) = 10 := rfl
    have h23 : (23 : (ZMod 23)[X]) = 0 := by
      have : (C (23 : ZMod 23) : (ZMod 23)[X]) = 0 := by
        rw [show (23 : ZMod 23) = 0 by decide, C_0]
      exact this
    rw [h1, h2]
    linear_combination (X ^ 2 - 7 * X + 13) * h23
  refine ⟨fun x y z hxy hxz hyz hx hy hz p hp => ?_, fun n _ _ M p => trace_pow_modEq M p, hfac, ?_⟩
  · have h := trace_pow_modEq A p hp
    rw [show A.trace = 0 by decide] at h
    obtain ⟨m, hm⟩ := Int.modEq_zero_iff_dvd.1 h
    exact ⟨m, by rw [sum_pow hxy hxz hyz hx hy hz, hm]⟩
  · have h3 : (10 : ZMod 23) ≠ 3 := by decide
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    have hne : (X - C 3 : (ZMod 23)[X]) * (X - C 10) ^ 2 ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _))
    rw [hfac, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C_pow, rootMultiplicity_X_sub_C,
      ite_eq_right h3]

end Arche.Developments.PointLinePlane.Claim5
