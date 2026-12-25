import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false

namespace Arche.Developments.TiltedEllipse.Claim6

open Matrix

/-!
Certificate for the claim `m6` of `dev.lin.spectral.symmetric.tilted-ellipse`, stated in the problem
"The largest eigenvalue, from below". Here `v ⬝ᵥ w` is the usual product of two columns.
-/

/-- `L` is the largest eigenvalue of `A`: it is an eigenvalue, with a real eigenvector different
from 0, and no real eigenvalue is larger. -/
def IsLargestEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  IsGreatest {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} L

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- For a real matrix symmetric means Hermitian. -/
theorem isHermitian (hA : A.IsSymm) : A.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA

/-- A real symmetric matrix with at least one row has a largest eigenvalue. -/
theorem exists_largest (hn : 1 ≤ n) (hA : A.IsSymm) : ∃ L, IsLargestEigenvalue A L := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH := isHermitian hA
  obtain ⟨i, hi⟩ := Finite.exists_max hH.eigenvalues
  refine ⟨hH.eigenvalues i, ⟨⇑(hH.eigenvectorBasis i), ?_, hH.mulVec_eigenvectorBasis i⟩, ?_⟩
  · intro h
    exact hH.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  · rintro μ ⟨v, hv, hμ⟩
    have hs : μ ∈ spectrum ℝ A := by
      rw [← Matrix.spectrum_mulVecLin]
      exact (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2
          (by simpa using hμ), hv⟩)).mem_spectrum
    rw [hH.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨j, rfl⟩ := hs
    exact hi j

/-- If `L` is the largest eigenvalue, then `L I - A` is positive semidefinite. -/
theorem posSemidef (hA : A.IsSymm) {L : ℝ} (hL : IsLargestEigenvalue A L) :
    (L • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
  have hH : (L • (1 : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    isHermitian (by simp [Matrix.IsSymm, hA.eq])
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have h := hH.mulVec_eigenvectorBasis i
  have : L - hH.eigenvalues i ≤ L := by
    refine hL.2 ⟨⇑(hH.eigenvectorBasis i), ?_, ?_⟩
    · intro h0
      exact hH.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)
    · rw [sub_mulVec, smul_mulVec, one_mulVec] at h
      rw [sub_smul, ← h, sub_sub_cancel]
  change 0 ≤ hH.eigenvalues i
  linarith

/-- The product of `v` with `(L I - A) v`. -/
theorem dot_sub (L : ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ ((L • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ v)
      = L * (v ⬝ᵥ v) - (A *ᵥ v) ⬝ᵥ v := by
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v (A *ᵥ v)]

/-- `⟨Av, v⟩ ≤ L ⟨v, v⟩` for the largest eigenvalue `L`. -/
theorem le_largest (hA : A.IsSymm) {L : ℝ} (hL : IsLargestEigenvalue A L) (v : Fin n → ℝ) :
    (A *ᵥ v) ⬝ᵥ v ≤ L * (v ⬝ᵥ v) := by
  have h := (posSemidef hA hL).dotProduct_mulVec_nonneg v
  rw [dot_sub] at h
  linarith

/-- Equality holds exactly if `Av = L v`. -/
theorem eq_largest_iff (hA : A.IsSymm) {L : ℝ} (hL : IsLargestEigenvalue A L) (v : Fin n → ℝ) :
    (A *ᵥ v) ⬝ᵥ v = L * (v ⬝ᵥ v) ↔ A *ᵥ v = L • v := by
  have h := (posSemidef hA hL).dotProduct_mulVec_zero_iff (x := v)
  rw [dot_sub, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, sub_eq_zero] at h
  exact eq_comm.trans (h.trans eq_comm)

/-- The claim `m6`. -/
theorem certificate :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → A.IsSymm →
      -- there is a largest eigenvalue
      (∃ L, IsLargestEigenvalue A L) ∧
      ∀ L, IsLargestEigenvalue A L →
        -- `⟨Av, v⟩ ≤ L ⟨v, v⟩`, with equality exactly if `Av = L v`
        (∀ v : Fin n → ℝ, (A *ᵥ v) ⬝ᵥ v ≤ L * (v ⬝ᵥ v) ∧
          ((A *ᵥ v) ⬝ᵥ v = L * (v ⬝ᵥ v) ↔ A *ᵥ v = L • v)) ∧
        -- the entries on the diagonal
        (∀ i, A i i ≤ L) ∧
        -- the sum of all entries, with equality exactly if every row has the sum `L`
        (∑ i, ∑ j, A i j) / n ≤ L ∧
        ((∑ i, ∑ j, A i j) / n = L ↔ ∀ i, ∑ j, A i j = L)) ∧
    -- the matrix without the last row and the last column, for `n = m + 1` with `m ≥ 1`
    (∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), 1 ≤ m → A.IsSymm →
      (∃ M, IsLargestEigenvalue (A.submatrix Fin.castSucc Fin.castSucc) M) ∧
      ∀ L M, IsLargestEigenvalue A L →
        IsLargestEigenvalue (A.submatrix Fin.castSucc Fin.castSucc) M → M ≤ L) := by
  refine ⟨fun n A hn hA => ⟨exists_largest hn hA, fun L hL =>
    ⟨fun v => ⟨le_largest hA hL v, eq_largest_iff hA hL v⟩, fun i => ?_, ?_⟩⟩,
    fun m A hm hA => ⟨exists_largest hm (hA.submatrix _), fun L M hL hM => ?_⟩⟩
  · simpa using le_largest hA hL (Pi.single i 1)
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hrow : A *ᵥ (fun _ => 1) = fun i => ∑ j, A i j := by
      ext i; simp [mulVec, dotProduct]
    have h1 : (A *ᵥ (fun _ => 1)) ⬝ᵥ (fun _ => 1) = ∑ i, ∑ j, A i j := by
      rw [hrow]; simp [dotProduct]
    have h2 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = n := by simp [dotProduct]
    have hle := le_largest hA hL (fun _ => 1)
    have heq := eq_largest_iff hA hL (fun _ => 1)
    rw [h1, h2] at hle heq
    refine ⟨(div_le_iff₀ hn0).2 hle, ?_⟩
    rw [div_eq_iff hn0.ne', heq, hrow, funext_iff]
    simp
  · obtain ⟨w, hw, hwM⟩ := hM.1
    have hle := le_largest hA hL (Fin.snoc w 0 : Fin (m + 1) → ℝ)
    have h1 : (Fin.snoc w 0 : Fin (m + 1) → ℝ) ⬝ᵥ (Fin.snoc w 0 : Fin (m + 1) → ℝ) = w ⬝ᵥ w := by
      simp [dotProduct, Fin.sum_univ_castSucc]
    have h2 : (A *ᵥ (Fin.snoc w 0 : Fin (m + 1) → ℝ)) ⬝ᵥ (Fin.snoc w 0 : Fin (m + 1) → ℝ)
        = (A.submatrix Fin.castSucc Fin.castSucc *ᵥ w) ⬝ᵥ w := by
      simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
    rw [h1, h2, hwM, smul_dotProduct, smul_eq_mul] at hle
    have hpos : 0 < w ⬝ᵥ w := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)) fun h => ?_
      exact hw (dotProduct_self_eq_zero.1 h.symm)
    exact le_of_mul_le_mul_right hle hpos

end Arche.Developments.TiltedEllipse.Claim6
