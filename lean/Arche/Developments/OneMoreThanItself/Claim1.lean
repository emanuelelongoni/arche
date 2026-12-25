import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneMoreThanItself.Claim1

open Module.End

/-!
Certificate for the claim `m1` of `dev.lin.annihilate.equation.one-more-than-itself`, stated in the
opening and in the section "Only the equation". The `1` in `T ^ 2 = T + 1` is the identity.
-/

/-- The operator `(x, y) ↦ (y, x + y)` on the real plane. -/
def shift : Module.End ℝ (Fin 2 → ℝ) where
  toFun v := ![v 1, v 0 + v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
    ring

/-- The formula for `shift`. -/
theorem shift_apply (v : Fin 2 → ℝ) : shift v = ![v 1, v 0 + v 1] := rfl

/-- The vector `(1, c)` is an eigenvector of `shift` for every number `c` with `c ^ 2 = c + 1`. -/
theorem shift_eigenvalue (c : ℝ) (hc : c ^ 2 = c + 1) : HasEigenvalue shift c := by
  refine hasEigenvalue_of_hasEigenvector (x := ![1, c])
    (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, fun h => by simpa using congrFun h 0⟩)
  rw [shift_apply]
  ext i
  fin_cases i
  · simp
  · simp
    linear_combination -hc

/-- The real solutions of `c ^ 2 = c + 1`. -/
theorem golden (c : ℝ) :
    c ^ 2 = c + 1 ↔ c = (1 + Real.sqrt 5) / 2 ∨ c = (1 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have h0 : (c - (1 + Real.sqrt 5) / 2) * (c - (1 - Real.sqrt 5) / 2) = 0 := by
      linear_combination h - h5 / 4
    exact (mul_eq_zero.1 h0).imp sub_eq_zero.1 sub_eq_zero.1
  · rintro (rfl | rfl) <;> linear_combination h5 / 4

/-- An eigenvalue of an operator with `T ^ 2 = T + 1` solves the same equation. -/
theorem key {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V)
    (hT : T ^ 2 = T + 1) (c : K) (v : V) (hv : v ≠ 0) (h : T v = c • v) : c ^ 2 = c + 1 := by
  have h1 : (T ^ 2) v = T v + v := by rw [hT]; rfl
  rw [pow_two, mul_apply_eq_comp, h, map_smul, h] at h1
  have h2 : (c ^ 2 - (c + 1)) • v = 0 := by
    rw [sub_smul, add_smul, one_smul, ← h1, smul_smul, pow_two, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)

/-- Let `T` be an operator on a vector space over a field, of any dimension, with `T ^ 2 = T + 1`.
Then `T (T - 1) = (T - 1) T = 1`, and `T ^ n = F_n T + F_(n-1)` for `n ≥ 1`, with the Fibonacci
numbers. If `T v = c v` with `v ≠ 0`, then `c ^ 2 = c + 1`. Over the real numbers `c` is then
`(1 + √5) / 2` or `(1 - √5) / 2`. On the real plane there is such an operator, and both numbers are
eigenvalues of it. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V),
      T ^ 2 = T + 1 →
        T * (T - 1) = 1 ∧ (T - 1) * T = 1 ∧
        (∀ n : ℕ, 1 ≤ n →
          T ^ n = (Nat.fib n : K) • T + (Nat.fib (n - 1) : K) • (1 : Module.End K V)) ∧
        ∀ (c : K) (v : V), v ≠ 0 → T v = c • v → c ^ 2 = c + 1) ∧
    (Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ ∀ n, Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V), T ^ 2 = T + 1 →
      ∀ (c : ℝ) (v : V), v ≠ 0 → T v = c • v →
        c = (1 + Real.sqrt 5) / 2 ∨ c = (1 - Real.sqrt 5) / 2) ∧
    ∃ T : Module.End ℝ (Fin 2 → ℝ), T ^ 2 = T + 1 ∧
      HasEigenvalue T ((1 + Real.sqrt 5) / 2) ∧ HasEigenvalue T ((1 - Real.sqrt 5) / 2) := by
  refine ⟨fun K V _ _ _ T hT => ⟨?_, ?_, ?_, key T hT⟩,
    ⟨Nat.fib_zero, Nat.fib_one, fun n => Nat.fib_add_two⟩,
    fun V _ _ T hT c v hv h => (golden c).1 (key T hT c v hv h),
    shift, ?_, shift_eigenvalue _ ((golden _).2 (Or.inl rfl)),
    shift_eigenvalue _ ((golden _).2 (Or.inr rfl))⟩
  · rw [mul_sub, mul_one, ← pow_two, hT, add_sub_cancel_left]
  · rw [sub_mul, one_mul, ← pow_two, hT, add_sub_cancel_left]
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, hT]
      simp only [Nat.add_sub_cancel, Nat.fib_add_two, Nat.cast_add]
      module
  · refine LinearMap.ext fun v => ?_
    rw [pow_two, mul_apply_eq_comp]
    change shift (shift v) = shift v + v
    rw [shift_apply, shift_apply]
    ext i
    fin_cases i <;> simp <;> ring

end Arche.Developments.OneMoreThanItself.Claim1
