import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InAndOut.Claim4

open Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.tensors.maps.in-and-out`, stated in the problem
"A difference that should be zero". In `ℝ[X]` the letter `X` is the polynomial `x`.
-/

/-- Multiplication by `x` on the real polynomials. -/
noncomputable def mulX : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ (X : ℝ[X])

/-- The derivative on the real polynomials. -/
noncomputable def der : Module.End ℝ ℝ[X] := Polynomial.derivative

/-- The matrix of the derivative on the basis `1, x, ..., x^(p-1)`: column `j` holds the number `j`
in row `j - 1`. -/
def derMatrix (p : ℕ) : Matrix (Fin p) (Fin p) (ZMod p) :=
  fun i j => if (i : ℕ) + 1 = j then ((j : ℕ) : ZMod p) else 0

/-- The matrix of multiplication by `x` on the basis `1, x, ..., x^(p-1)`, where `x^p` counts as 0:
column `j` holds a 1 in row `j + 1`, if there is such a row. -/
def mulXMatrix (p : ℕ) : Matrix (Fin p) (Fin p) (ZMod p) :=
  fun i j => if (i : ℕ) = j + 1 then 1 else 0

/-- The real polynomials have infinite dimension. -/
theorem not_finite : ¬ FiniteDimensional ℝ ℝ[X] := Polynomial.not_finite

/-- Every real polynomial is a derivative. -/
theorem der_surjective : Function.Surjective der := by
  intro q
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    change derivative _ = _
    rw [derivative_monomial]
    simp [div_mul_cancel₀ _ this]

/-- Multiplication by `x` loses nothing. -/
theorem mulX_injective : Function.Injective mulX := fun _ _ h => mul_left_cancel₀ X_ne_zero h

/-- The columns of `derMatrix` hold the coefficients of the derivatives of the powers. -/
theorem derMatrix_spec (p : ℕ) (j : Fin p) :
    ∑ i : Fin p, C (derMatrix p i j) * X ^ (i : ℕ) = derivative ((X : (ZMod p)[X]) ^ (j : ℕ)) := by
  obtain ⟨j, hj⟩ := j
  rw [derivative_X_pow]
  cases j with
  | zero => simp [derMatrix]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp [derMatrix]
    · intro i _ hi
      have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      simp [derMatrix, this]
    · simp

/-- The columns of `mulXMatrix` before the last one hold the coefficients of `x * x^j`. -/
theorem mulXMatrix_spec (p : ℕ) (j : Fin p) (hj : (j : ℕ) + 1 < p) :
    ∑ i : Fin p, C (mulXMatrix p i j) * X ^ (i : ℕ) = (X : (ZMod p)[X]) * X ^ (j : ℕ) := by
  rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
  · simp [mulXMatrix, pow_succ']
  · intro i _ hi
    have : (i : ℕ) ≠ j + 1 := fun h => hi (Fin.ext h)
    simp [mulXMatrix, this]
  · simp

/-- The last column of `mulXMatrix` is 0. -/
theorem mulXMatrix_last (p : ℕ) (j : Fin p) (hj : (j : ℕ) + 1 = p) (i : Fin p) :
    mulXMatrix p i j = 0 := ite_eq_right (by omega)

/-- The entries of `DX`: on the diagonal `j + 1`, but 0 in the last place, which is `p` again. -/
theorem der_mul_mulX (p : ℕ) (i j : Fin p) :
    (derMatrix p * mulXMatrix p) i j = if i = j then ((j : ℕ) : ZMod p) + 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < p
  · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
    · simp [derMatrix, mulXMatrix, Fin.ext_iff]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext h)
      simp [mulXMatrix, this]
    · simp
  · have hp : (j : ℕ) + 1 = p := by omega
    have h0 : ((j : ℕ) : ZMod p) + 1 = 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, hp, ZMod.natCast_self]
    simp [mulXMatrix_last p j hp, h0]

/-- The entries of `XD`: on the diagonal `j`. -/
theorem mulX_mul_der (p : ℕ) (i j : Fin p) :
    (mulXMatrix p * derMatrix p) i j = if i = j then ((j : ℕ) : ZMod p) else 0 := by
  obtain ⟨j, hj⟩ := j
  rw [Matrix.mul_apply]
  cases j with
  | zero => simp [derMatrix]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp [derMatrix, mulXMatrix, Fin.ext_iff]
    · intro l _ hl
      have : (l : ℕ) ≠ k := fun h => hl (Fin.ext h)
      simp [derMatrix, this]
    · simp

/-- The claim `m4`. -/
theorem certificate :
    -- on the real polynomials: what the two operators do, and `DX - XD = 1`
    ((∀ q, mulX q = X * q) ∧ (∀ q, der q = derivative q) ∧ der * mulX - mulX * der = 1) ∧
    -- none of `D`, `X`, `1` has an image of finite dimension
    (¬ FiniteDimensional ℝ (LinearMap.range der) ∧
      ¬ FiniteDimensional ℝ (LinearMap.range mulX) ∧
      ¬ FiniteDimensional ℝ (LinearMap.range (1 : Module.End ℝ ℝ[X]))) ∧
    -- real matrices of size `n ≥ 1`
    (∀ n : ℕ, 1 ≤ n → ¬ ∃ S T : Matrix (Fin n) (Fin n) ℝ, S * T - T * S = 1) ∧
    -- the field with `p` elements
    (∀ p : ℕ, p.Prime →
      -- the columns of the first matrix are the derivatives of the powers `x^j`, `j < p`
      (∀ j : Fin p, ∑ i : Fin p, C (derMatrix p i j) * X ^ (i : ℕ) =
        derivative ((X : (ZMod p)[X]) ^ (j : ℕ))) ∧
      -- the columns of the second are the products `x * x^j`, and 0 for `j = p - 1`
      (∀ j : Fin p, (j : ℕ) + 1 < p → ∑ i : Fin p, C (mulXMatrix p i j) * X ^ (i : ℕ) =
        (X : (ZMod p)[X]) * X ^ (j : ℕ)) ∧
      (∀ j : Fin p, (j : ℕ) + 1 = p → ∀ i, mulXMatrix p i j = 0) ∧
      derMatrix p * mulXMatrix p - mulXMatrix p * derMatrix p = 1) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, fun p _ =>
    ⟨derMatrix_spec p, mulXMatrix_spec p, mulXMatrix_last p, ?_⟩⟩
  · refine LinearMap.ext fun q => ?_
    change derivative (X * q) - X * derivative q = q
    rw [derivative_mul, derivative_X]
    ring
  · rw [LinearMap.range_eq_top.2 der_surjective]
    exact fun h => not_finite (Module.Finite.equiv Submodule.topEquiv)
  · exact fun h => not_finite
      (Module.Finite.equiv (LinearEquiv.ofInjective mulX mulX_injective).symm)
  · rw [LinearMap.range_eq_top.2 fun q => ⟨q, rfl⟩]
    exact fun h => not_finite (Module.Finite.equiv Submodule.topEquiv)
  · rintro n hn ⟨S, T, h⟩
    have h' := congrArg Matrix.trace h
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one, Fintype.card_fin] at h'
    have : (n : ℝ) ≠ 0 := by positivity
    exact this h'.symm
  · ext i j
    rw [Matrix.sub_apply, der_mul_mulX, mulX_mul_der, Matrix.one_apply]
    split_ifs <;> simp

end Arche.Developments.InAndOut.Claim4
