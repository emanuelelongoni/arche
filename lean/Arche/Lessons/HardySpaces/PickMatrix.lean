import Arche.Lessons.HardySpaces.Shared
import Mathlib.Analysis.Matrix.PosDef

/-!
# The two conditions of `ana.hardy.pick`

The definitions that both proofs of the theorem of Pick and Nevanlinna use, and the inequality of
the entries of a positive semidefinite matrix.
-/

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Arche.Lessons.HardySpaces.PickMatrix

variable {n : ℕ}

/-- Condition (1): a holomorphic function bounded by one with the given values. -/
def Solvable (z w : Fin n → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧ ∀ i, f (z i) = w i

/-- The matrix of Pick. -/
def Q (z w : Fin n → ℂ) (i j : Fin n) : ℂ :=
  (1 - w i * conj (w j)) / (1 - z i * conj (z j))

/-- Positive semidefinite, spelled out as in the atom. -/
def Psd (M : Fin n → Fin n → ℂ) : Prop :=
  ∀ c : Fin n → ℂ, 0 ≤ ∑ i, ∑ j, M i j * c i * conj (c j)

lemma psd_iff (M : Fin n → Fin n → ℂ) : Psd M ↔ (Matrix.of M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  have e (c : Fin n → ℂ) : star c ⬝ᵥ (Matrix.of M).mulVec c =
      ∑ i, ∑ j, M i j * (star c) i * conj ((star c) j) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_conj]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  constructor
  · intro h c
    rw [e]
    exact h _
  · intro h c
    have := h (star c)
    rwa [e, star_star] at this

/-- The inequality of the entries of a positive semidefinite matrix. -/
lemma entries {M : Fin n → Fin n → ℂ} (h : Psd M) (i j : Fin n) :
    M i j * conj (M i j) ≤ M i i * M j j := by
  have p := (psd_iff M).mp h
  have d := (p.submatrix ![i,j]).det_nonneg
  have s : conj (M i j) = M j i := p.isHermitian.apply j i
  rw [Matrix.det_fin_two] at d
  simpa [s] using d

end Arche.Lessons.HardySpaces.PickMatrix
