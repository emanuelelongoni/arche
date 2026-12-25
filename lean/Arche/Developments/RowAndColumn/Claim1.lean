import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RowAndColumn.Claim1

open Matrix ComplexConjugate

/-!
Certificate for the claim `m1` of `dev.lin.spectral.normal.row-and-column`, stated in the opening
and in the guess.
-/

/-- The inner product `v₁ w̄₁ + v₂ w̄₂` of two pairs of complex numbers. -/
def ip (v w : Fin 2 → ℂ) : ℂ := v 0 * conj (w 0) + v 1 * conj (w 1)

/-- `v` is an eigenvector of `A`: it is not `0`, and `A v` is a multiple of `v`. -/
def IsEigenvector (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : Prop :=
  v ≠ 0 ∧ ∃ c : ℂ, A *ᵥ v = c • v

/-- The eigenvectors of the matrix with the rows `(1, 2)`, `(0, 3)`. -/
theorem second_eigenvector {v : Fin 2 → ℂ} (h : IsEigenvector !![1, 2; 0, 3] v) :
    ∃ t : ℂ, t ≠ 0 ∧ (v = t • ![1, 0] ∨ v = t • ![1, 1]) := by
  obtain ⟨h0, c, hc⟩ := h
  have e0 : v 0 + 2 * v 1 = c * v 0 := by simpa [mulVec, dotProduct] using congrFun hc 0
  have e1 : 3 * v 1 = c * v 1 := by simpa [mulVec, dotProduct] using congrFun hc 1
  have key : v 1 = 0 ∨ v 0 = v 1 := by
    rcases eq_or_ne (v 1) 0 with h1 | h1
    · exact Or.inl h1
    · have h3 : c = 3 := (mul_right_cancel₀ h1 e1).symm
      subst h3
      exact Or.inr (by linear_combination -(1 / 2 : ℂ) * e0)
  have h00 : v 0 ≠ 0 := by
    intro hz
    refine h0 (funext fun i => ?_)
    rcases key with h1 | h1
    · fin_cases i
      · exact hz
      · exact h1
    · fin_cases i
      · exact hz
      · exact h1.symm.trans hz
  refine ⟨v 0, h00, ?_⟩
  rcases key with h1 | h1
  · left
    ext i
    fin_cases i <;> simp [h1]
  · right
    ext i
    fin_cases i <;> simp [h1]

/-- The claim `m1`. -/
theorem certificate :
    -- the quarter turn, and its two perpendicular eigenvectors
    (!![0, -1; 1, 0] *ᵥ ![1, Complex.I] = (-Complex.I) • ![1, Complex.I] ∧
      !![0, -1; 1, 0] *ᵥ ![1, -Complex.I] = Complex.I • ![1, -Complex.I] ∧
      ip ![1, Complex.I] ![1, -Complex.I] = 0) ∧
    -- the first matrix of the guess, with its eigenvalues `1 + 2i` and `1 - 2i`
    (!![1, 2; -2, 1] *ᵥ ![1, Complex.I] = (1 + 2 * Complex.I) • ![1, Complex.I] ∧
      !![1, 2; -2, 1] *ᵥ ![1, -Complex.I] = (1 - 2 * Complex.I) • ![1, -Complex.I]) ∧
    -- the third one, with its eigenvalues `1 + i` and `1 - i`; its eigenvectors are perpendicular
    (!![1, Complex.I; Complex.I, 1] *ᵥ (![1, 1] : Fin 2 → ℂ) =
        (1 + Complex.I) • (![1, 1] : Fin 2 → ℂ) ∧
      !![1, Complex.I; Complex.I, 1] *ᵥ (![1, -1] : Fin 2 → ℂ) =
        (1 - Complex.I) • (![1, -1] : Fin 2 → ℂ) ∧
      ip (![1, 1] : Fin 2 → ℂ) (![1, -1] : Fin 2 → ℂ) = 0) ∧
    -- the second one: the eigenvalues `1` and `3`
    (IsEigenvector !![1, 2; 0, 3] (![1, 0] : Fin 2 → ℂ) ∧
      IsEigenvector !![1, 2; 0, 3] (![1, 1] : Fin 2 → ℂ) ∧
      !![1, 2; 0, 3] *ᵥ (![1, 0] : Fin 2 → ℂ) = (1 : ℂ) • (![1, 0] : Fin 2 → ℂ) ∧
      !![1, 2; 0, 3] *ᵥ (![1, 1] : Fin 2 → ℂ) = (3 : ℂ) • (![1, 1] : Fin 2 → ℂ)) ∧
    -- each eigenvector is a multiple of one of these two
    (∀ v, IsEigenvector !![1, 2; 0, 3] v →
      ∃ t : ℂ, v = t • (![1, 0] : Fin 2 → ℂ) ∨ v = t • (![1, 1] : Fin 2 → ℂ)) ∧
    -- no two eigenvectors are perpendicular
    (∀ v w, IsEigenvector !![1, 2; 0, 3] v → IsEigenvector !![1, 2; 0, 3] w → ip v w ≠ 0) := by
  have a0 : !![1, 2; 0, 3] *ᵥ (![1, 0] : Fin 2 → ℂ) = (1 : ℂ) • (![1, 0] : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct]
  have a1 : !![1, 2; 0, 3] *ᵥ (![1, 1] : Fin 2 → ℂ) = (3 : ℂ) • (![1, 1] : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct]; norm_num
  have n0 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have n1 : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨⟨n0, 1, a0⟩, ⟨n1, 3, a1⟩, a0, a1⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · simp [ip]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
    linear_combination (-2 : ℂ) * Complex.I_mul_I
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
    · ring
    · linear_combination (-2 : ℂ) * Complex.I_mul_I
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
    ring
  · ext i; fin_cases i <;> simp [mulVec, dotProduct] <;> ring
  · simp [ip]
  · intro v hv
    obtain ⟨t, -, ht⟩ := second_eigenvector hv
    exact ⟨t, ht⟩
  · intro v w hv hw
    obtain ⟨s, hs, hv⟩ := second_eigenvector hv
    obtain ⟨t, ht, hw⟩ := second_eigenvector hw
    have ht' : conj t ≠ 0 := (map_ne_zero _).2 ht
    have hst : s * conj t ≠ 0 := mul_ne_zero hs ht'
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · simpa [ip] using ⟨hs, ht⟩
    · simpa [ip] using ⟨hs, ht⟩
    · simpa [ip] using ⟨hs, ht⟩
    · have : ip (s • ![1, 1]) (t • ![1, 1]) = 2 * (s * conj t) := by simp [ip]; ring
      rw [this]
      exact mul_ne_zero two_ne_zero hst

end Arche.Developments.RowAndColumn.Claim1
