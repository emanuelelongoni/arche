import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Two random steps whose product is a permutation are permutations. -/

open Matrix

namespace Arche.Lessons.Next.N13QuantumB.Chance

variable {n : ℕ}

/-- A random step between `n` states: entries `≥ 0`, and each column has the sum `1`. -/
def IsChance (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1

/-- The permutation matrix whose column `j` is the unit vector `e_{σ j}`. -/
def perm (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := of fun i j => if i = σ j then 1 else 0

/-- `M` is a permutation matrix. -/
def IsPerm (M : Matrix (Fin n) (Fin n) ℝ) : Prop := ∃ σ, M = perm σ

theorem mul_perm (N : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (N * perm σ) i j = N i (σ j) := by
  simp [Matrix.mul_apply, perm]

theorem perm_mul_perm (σ τ : Equiv.Perm (Fin n)) : perm σ * perm τ = perm (σ * τ) := by
  ext i j
  rw [mul_perm]
  simp only [perm, of_apply, Equiv.Perm.mul_apply]
  congr

theorem perm_one : perm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  simp only [perm, of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  congr

/-- Step 2: if `MN = 1` and `N k j > 0`, the column `k` of `M` is `e_j`. -/
theorem unit_column {M N : Matrix (Fin n) (Fin n) ℝ} (hM : IsChance M) (hN : IsChance N)
    (h : M * N = 1) {k j : Fin n} (hk : 0 < N k j) (i : Fin n) :
    M i k = if i = j then 1 else 0 := by
  have off (i : Fin n) (hi : i ≠ j) : M i k = 0 := by
    have zero : ∑ k, M i k * N k j = 0 := by
      rw [← Matrix.mul_apply, h, Matrix.one_apply_ne hi]
    have term := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ => mul_nonneg (hM.1 i k) (hN.1 k j)).1 zero k (Finset.mem_univ k)
    exact (mul_eq_zero.1 term).resolve_right hk.ne'
  by_cases hi : i = j
  · subst hi
    rw [ite_eq_left rfl, ← hM.2 k]
    exact (Finset.sum_eq_single i (fun b _ hb => off b hb) (by simp)).symm
  · rw [ite_eq_right hi, off i hi]

/-- Steps 2 to 4: the case `MN = 1`. -/
theorem of_one {M N : Matrix (Fin n) (Fin n) ℝ} (hM : IsChance M) (hN : IsChance N)
    (h : M * N = 1) : IsPerm M ∧ IsPerm N := by
  have pos (j : Fin n) : ∃ k, 0 < N k j := by
    by_contra none
    push Not at none
    have : ∑ k, N k j ≤ 0 := Finset.sum_nonpos fun k _ => none k
    linarith [hN.2 j]
  choose k hk using pos
  have inj : Function.Injective k := by
    intro j j' e
    have a := unit_column hM hN h (hk j) j
    have b := unit_column hM hN h (hk j') j
    rw [e, b] at a
    by_contra ne
    simp [ne] at a
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective k (Finite.injective_iff_bijective.1 inj)
  have eM : M = perm τ⁻¹ := by
    ext i c
    obtain ⟨j, rfl⟩ := τ.surjective c
    rw [show τ j = k j from rfl, unit_column hM hN h (hk j) i, perm, of_apply,
      show τ⁻¹ (k j) = j from τ.symm_apply_apply j]
  refine ⟨⟨_, eM⟩, τ, ?_⟩
  calc N = perm τ * perm τ⁻¹ * N := by rw [perm_mul_perm, mul_inv_cancel, perm_one, one_mul]
    _ = perm τ := by rw [Matrix.mul_assoc, ← eM, h, mul_one]

/-- ana.quantum.chance-does-not-cancel.proof. -/
theorem chance_does_not_cancel {M N : Matrix (Fin n) (Fin n) ℝ} (hM : IsChance M)
    (hN : IsChance N) (h : IsPerm (M * N)) : IsPerm M ∧ IsPerm N := by
  obtain ⟨σ, hσ⟩ := h
  -- Step 1: `N' = N P⁻¹` has the columns of `N` in another order, and `M N' = 1`.
  have hN' : IsChance (N * perm σ⁻¹) := by
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · rw [mul_perm]; exact hN.1 _ _
    · simp only [mul_perm]; exact hN.2 _
  have one : M * (N * perm σ⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, hσ, perm_mul_perm, mul_inv_cancel, perm_one]
  obtain ⟨pM, τ, hτ⟩ := of_one hM hN' one
  refine ⟨pM, τ * σ, ?_⟩
  rw [← perm_mul_perm, ← hτ, Matrix.mul_assoc, perm_mul_perm, inv_mul_cancel, perm_one, mul_one]

end Arche.Lessons.Next.N13QuantumB.Chance
