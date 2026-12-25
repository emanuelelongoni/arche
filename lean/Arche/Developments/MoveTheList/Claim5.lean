import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option autoImplicit false

namespace Arche.Developments.MoveTheList.Claim5

open Polynomial

/-!
Certificate for the claim `m5` of `dev.lin.annihilate.cyclic.move-the-list`, stated in the problem
"A step to the right, written with derivatives". The space of the real polynomials of degree at most
`n` is `degreeLE ℝ n`; the polynomial 0 belongs to it.
-/

/-- The derivative, as an operator on the real polynomials of degree at most `n`. -/
noncomputable def D (n : ℕ) : Module.End ℝ (degreeLE ℝ n) :=
  (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]).restrict fun f hf => by
    rw [mem_degreeLE] at hf ⊢
    exact degree_derivative_le.trans hf

/-- The step `(E f)(x) = f (x + 1)`, as an operator on the real polynomials of degree at most `n`.
Here `taylor 1 f` is `f` with `x + 1` put for `x`. -/
noncomputable def E (n : ℕ) : Module.End ℝ (degreeLE ℝ n) :=
  (taylor (1 : ℝ)).restrict fun f hf => by
    rw [mem_degreeLE] at hf ⊢
    rwa [degree_taylor]

/-- The polynomial `x ^ n`, as an element of the space. -/
noncomputable def top (n : ℕ) : degreeLE ℝ n :=
  ⟨X ^ n, mem_degreeLE.2 (degree_X_pow_le n)⟩

/-- `D ^ k` is the `k`th derivative. -/
theorem coe_D_pow (n k : ℕ) (f : degreeLE ℝ n) :
    (((D n ^ k) f : degreeLE ℝ n) : ℝ[X]) = derivative^[k] (f : ℝ[X]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]
    rfl

/-- The space of the polynomials of degree at most `n` has the dimension `n + 1`. -/
theorem finrank_space (n : ℕ) : Module.finrank ℝ (degreeLE ℝ n) = n + 1 := by
  rw [← degreeLT_succ_eq_degreeLE, (degreeLTEquiv ℝ (n + 1)).finrank_eq, Module.finrank_fin_fun]

/-- The claim `m5`. -/
theorem certificate (n : ℕ) :
    -- the two operators are what the claim says
    (∀ f : degreeLE ℝ n, ((D n f : degreeLE ℝ n) : ℝ[X]) = derivative (f : ℝ[X])) ∧
    (∀ (f : degreeLE ℝ n) (x : ℝ),
      ((E n f : degreeLE ℝ n) : ℝ[X]).eval x = (f : ℝ[X]).eval (x + 1)) ∧
    -- `x ^ n, D x ^ n, ..., D ^ n x ^ n` are a basis
    (∃ b : Module.Basis (Fin (n + 1)) ℝ (degreeLE ℝ n), ∀ k, b k = (D n ^ (k : ℕ)) (top n)) ∧
    -- the operators commute
    E n * D n = D n * E n ∧
    -- `E` is the sum of `D ^ k / k!`
    E n = ∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℝ)) • D n ^ k := by
  refine ⟨fun f => rfl, fun f x => taylor_eval 1 (f : ℝ[X]) x, ?_, ?_, ?_⟩
  · have hli : LinearIndependent ℝ (fun k : Fin (n + 1) => (D n ^ (k : ℕ)) (top n)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h := congrArg (fun f : degreeLE ℝ n => (f : ℝ[X]).coeff (n - j)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, coe_D_pow, top,
        iterate_derivative_X_pow_eq_smul, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
        coeff_X_pow, ZeroMemClass.coe_zero, coeff_zero] at h
      rw [Finset.sum_eq_single j] at h
      · have hd : ((n.descFactorial j : ℕ) : ℝ) ≠ 0 := by
          rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
          omega
        simpa [hd] using h
      · intro k _ hk
        have : n - (j : ℕ) ≠ n - k := fun h => hk (Fin.ext (by omega))
        simp [this]
      · simp
    exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_space]),
      fun k => by simp⟩
  · refine LinearMap.ext fun f => Subtype.ext ?_
    change taylor 1 (derivative (f : ℝ[X])) = derivative (taylor 1 (f : ℝ[X]))
    simp [taylor_apply, derivative_comp]
  · refine LinearMap.ext fun f => Subtype.ext (Polynomial.funext fun x => ?_)
    change (taylor 1 (f : ℝ[X])).eval x = _
    have hf : (f : ℝ[X]).natDegree < n + 1 :=
      Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 f.2))
    have h1 : (taylor 1 (f : ℝ[X])).eval x = (taylor x (f : ℝ[X])).eval 1 := by
      rw [taylor_eval, taylor_eval, add_comm]
    rw [h1, eval_eq_sum_range' (by rwa [natDegree_taylor])]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul, coe_D_pow, eval_finsetSum, eval_smul, one_pow, mul_one, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← mul_assoc, one_div, inv_mul_cancel₀ hk, one_mul]

end Arche.Developments.MoveTheList.Claim5
