import Mathlib
import Arche.Developments.WhichPermutations.Claim3

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryRelationsWhichPermutations1.Unity

/-- The three rotations of the ordered list c, ωc, ω²c. -/
def Rotation (π : Equiv.Perm (Fin 3)) : Prop :=
  π = 1 ∨ π = c[0,1,2] ∨ π = c[0,2,1]

/-- The quotient of the second and first roots determines the image of ω. -/
private theorem action {K : Type*} [Field K] [Algebra ℚ K] (r : Fin 3 → K) (w : K)
    (advance : ∀ i, r (i+1) = w * r i) (nz : r 0 ≠ 0)
    (π : Equiv.Perm (Fin 3)) (σ : K ≃ₐ[ℚ] K) (h : ∀ i, σ (r i) = r (π i)) :
    (Rotation π → σ w = w) ∧ (¬ Rotation π → σ w = w ^ 2) := by
  have move : σ w * r (π 0) = r (π 1) := by
    rw [← h, ← map_mul, ← advance, h]
    rfl
  have ne : r (π 0) ≠ 0 := by rw [← h]; exact (map_ne_zero σ).mpr nz
  constructor
  · intro rot
    have e : π 1 = π 0 + 1 := (show ∀ p : Equiv.Perm (Fin 3),
      (p = 1 ∨ p = c[0,1,2] ∨ p = c[0,2,1]) → p 1 = p 0 + 1 by decide) π rot
    exact mul_right_cancel₀ ne (by rw [move, e, advance])
  · intro rev
    have e : π 1 = π 0 + 1 + 1 := (show ∀ p : Equiv.Perm (Fin 3),
      ¬ (p = 1 ∨ p = c[0,1,2] ∨ p = c[0,2,1]) → p 1 = p 0 + 1 + 1 by decide) π rev
    exact mul_right_cancel₀ ne (by rw [move, e, advance, advance, sq, mul_assoc])

open Arche.Developments.AllOrNone.Claim3 (L w r r_cube)
open Arche.Developments.WhichPermutations.Claim3 (number all_six)
open Arche.Lessons.First.W7Embeddings.NormalLattice (c ω ω_cube)

/-- L is ℚ(c, ω), w is ω in L and r i is ωⁱc in L. -/
def Claim : Prop :=
  ∀ π : Equiv.Perm (Fin 3),
    (∃! σ : L ≃ₐ[ℚ] L, ∀ i, σ (r i) = r (π i)) ∧
    ∀ σ : L ≃ₐ[ℚ] L, (∀ i, σ (r i) = r (π i)) →
      (Rotation π → σ w = w) ∧ (¬ Rotation π → σ w = w ^ 2)

theorem proof : Claim := by
  intro π
  constructor
  · obtain ⟨σ,h,uniq⟩ := all_six ((number.symm.trans π).trans number)
    refine ⟨σ, fun i => ?_, fun τ hτ => uniq τ ?_⟩
    · have eq := h (number i)
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply] at eq
      exact eq
    · intro x
      obtain ⟨i,rfl⟩ := number.surjective x
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hτ i
  · have advance (i : Fin 3) : r (i+1) = w * r i := by
      apply Subtype.ext
      change ω ^ (i + 1 : Fin 3).val * c = ω * (ω ^ i.val * c)
      fin_cases i
      · simp
      · change ω ^ 2 * c = ω * (ω ^ 1 * c)
        ring
      · change ω ^ 0 * c = ω * (ω ^ 2 * c)
        rw [← mul_assoc, ← pow_succ', ω_cube, pow_zero]
    have nz : r 0 ≠ 0 := by
      intro h
      have e := r_cube 0
      rw [h] at e
      norm_num at e
    exact action r w advance nz π

end Arche.Lessons.Astra.ClaimsDevFldSymmetryRelationsWhichPermutations1.Unity
