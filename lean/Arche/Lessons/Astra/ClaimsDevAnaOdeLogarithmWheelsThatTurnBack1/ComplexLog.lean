import Arche.Lessons.MissingAlgebra.Linear.ExponentialParts

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.ComplexLog

open Matrix Module
open scoped Matrix.Norms.Operator
open Arche.Lessons.Operator.Diagonal (Diag)
open Arche.Lessons.MissingAlgebra.Linear.ExponentialParts

variable {n : ℕ}

/-- Transport the ordinary matrix exponential to the basis used to compute `expo`. -/
private theorem compareExp (B : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp B = 1 ↔ expo (Matrix.toLin' B) = 1 := by
  let e := (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).trans mat
  have hc : Continuous e := e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have he : e (NormedSpace.exp B) = NormedSpace.exp (e B) := NormedSpace.map_exp e hc B
  rw [← e.injective.eq_iff, he, map_one]
  change NormedSpace.exp (e B) = 1 ↔ mat.symm (NormedSpace.exp (e B)) = 1
  exact ⟨fun h => by rw [h, map_one], fun h => mat.symm.injective (h.trans (map_one mat.symm).symm)⟩

/-- An eigenbasis and the full condition on all eigenvalues, in arbitrary size. -/
theorem certificate (B : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp B = 1 ↔ Diag (Matrix.toLin' B) ∧
      ∀ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = z • v) →
        ∃ k : ℤ, z = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [compareExp]
  let T := Matrix.toLin' B
  constructor
  · intro h
    constructor
    · obtain ⟨⟨⟨D, N⟩, ⟨hs, hc, hd, hn⟩, -⟩, -⟩ :=
        Arche.Lessons.Operator.JordanChevalley.decomposition T (IsAlgClosed.splits _)
      apply (exponentialParts T D N hs hc.eq hd hn).2.2.1.mpr
      change expo T = 1 at h
      rw [h]
      exact ⟨finBasis ℂ _, fun i => ⟨1, (one_smul ℂ _).symm⟩⟩
    · rintro z ⟨v, hv, he⟩
      have hh := expo_eigen (show Matrix.toLin' B v = z • v from he)
      rw [h, one_apply_eq_self] at hh
      exact Complex.exp_eq_one_iff.mp
        (smul_left_injective ℂ hv (hh.symm.trans (one_smul ℂ v).symm))
  · rintro ⟨⟨b, hb⟩, hz⟩
    apply b.ext
    intro i
    obtain ⟨z, he⟩ := hb i
    have hz' := Complex.exp_eq_one_iff.mpr (hz z ⟨b i, b.ne_zero i, he⟩)
    rw [expo_eigen he, hz', one_smul, one_apply_eq_self]

end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.ComplexLog
