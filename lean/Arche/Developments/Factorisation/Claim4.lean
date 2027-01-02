import Arche.Drills.Items.Factorisation

set_option autoImplicit false

namespace Arche.Developments.Factorisation.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.pivot.lu.factorisation`, stated in the section
"With additions alone".

`Reaches A B` says that `B` is obtained from the square matrix `A` by steps, in any number, each of
which adds a multiple of one row to another row.
-/

open Matrix Arche.Drills.Items.Factorisation

/-- One step on a pair of rows: a multiple of the second is added to the first, or a multiple of the
first is added to the second. -/
def PairStep {K ι : Type*} [Field K] (p q : (ι → K) × (ι → K)) : Prop :=
  ∃ c : K, q = (p.1 + c • p.2, p.2) ∨ q = (p.1, p.2 + c • p.1)

/-- The claim `m4`. The rows of the first part are indexed by any type `ι`, so they may have any
length. -/
theorem certificate (K : Type*) [Field K] :
    -- `(r, s) → (r + s, s) → (r + s, -r) → (s, -r)`
    (∀ (ι : Type*) (r s : ι → K),
      PairStep (r, s) (r + s, s) ∧ PairStep (r + s, s) (r + s, -r) ∧
        PairStep (r + s, -r) (s, -r)) ∧
    -- if `1 ≠ -1`, additions never exchange two different rows of an invertible matrix
    ((1 : K) ≠ -1 → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), IsUnit A →
      ∀ i j : Fin n, i ≠ j → ¬ Reaches A (A.submatrix (Equiv.swap i j) id)) := by
  refine ⟨fun ι r s => ⟨⟨1, .inl ?_⟩, ⟨-1, .inr ?_⟩, ⟨1, .inl ?_⟩⟩, fun ne n A a i j ij h => ?_⟩
  · simp
  · simp
  · simp
  · have d := det_reaches h
    rw [det_permute, Equiv.Perm.sign_swap ij] at d
    have nz : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).1 a).ne_zero
    refine ne (mul_right_cancel₀ nz ?_)
    rw [one_mul]
    simpa using d.symm

end Arche.Developments.Factorisation.Claim4
