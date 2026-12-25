import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim9

/-!
Certificate for the claim `m9` of `dev.mod.first.cyclic.one-element`, stated in the section
"Does the module know its ideal?". The product of a matrix and a column is `A *ᵥ v`.
-/

open Matrix

/-- The `2 × 2` matrices over `ℚ`. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

/-- A matrix sends `(1, 0)` to its first column and `(0, 1)` to its second one. -/
theorem columns (A : Mat) : A *ᵥ ![1, 0] = (fun i => A i 0) ∧ A *ᵥ ![0, 1] = fun i => A i 1 := by
  constructor <;> ext i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The claim `m9`. -/
theorem certificate :
    -- each of the two columns generates `ℚ²`
    ((∀ v : Fin 2 → ℚ, ∃ A : Mat, A *ᵥ ![1, 0] = v) ∧
      ∀ v : Fin 2 → ℚ, ∃ A : Mat, A *ᵥ ![0, 1] = v) ∧
    -- the annihilators
    ({A : Mat | A *ᵥ ![1, 0] = 0} = {A | ∀ i, A i 0 = 0} ∧
      {A : Mat | A *ᵥ ![0, 1] = 0} = {A | ∀ i, A i 1 = 0}) ∧
    -- are different
    {A : Mat | A *ᵥ ![1, 0] = 0} ≠ {A : Mat | A *ᵥ ![0, 1] = 0} := by
  have h0 : {A : Mat | A *ᵥ ![1, 0] = 0} = {A | ∀ i, A i 0 = 0} := Set.ext fun A => by
    change A *ᵥ ![1, 0] = 0 ↔ _
    rw [(columns A).1, funext_iff]; rfl
  have h1 : {A : Mat | A *ᵥ ![0, 1] = 0} = {A | ∀ i, A i 1 = 0} := Set.ext fun A => by
    change A *ᵥ ![0, 1] = 0 ↔ _
    rw [(columns A).2, funext_iff]; rfl
  refine ⟨⟨fun v => ⟨Matrix.of fun i _ => v i, (columns _).1⟩,
    fun v => ⟨Matrix.of fun i _ => v i, (columns _).2⟩⟩, ⟨h0, h1⟩, fun h => ?_⟩
  rw [h0, h1] at h
  have hm : (!![0, 1; 0, 0] : Mat) ∈ {A : Mat | ∀ i, A i 0 = 0} := by
    intro i; fin_cases i <;> simp
  rw [h] at hm
  simpa using hm 0

end Arche.Developments.OneGenerator.Claim9
