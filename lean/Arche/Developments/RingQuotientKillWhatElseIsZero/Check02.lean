import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check02

universe u v

/-- `r*a - b*s`, `r*a*s` and `a*r - r*a` are always sent to `0`; `a + r` and
`r*s - s*r` need not be. The rings are not assumed commutative. -/
theorem certificate :
    (∀ (R : Type u) (S : Type v) [Ring R] [Ring S] (f : R →+* S) (a b r s : R),
      f a = 0 → f b = 0 →
        f (r * a - b * s) = 0 ∧ f (r * a * s) = 0 ∧ f (a * r - r * a) = 0) ∧
    (∃ (R S : Type) (_ : Ring R) (_ : Ring S) (f : R →+* S) (a b r : R),
      f a = 0 ∧ f b = 0 ∧ f (a + r) ≠ 0) ∧
    (∃ (R S : Type) (_ : Ring R) (_ : Ring S) (f : R →+* S) (a b r s : R),
      f a = 0 ∧ f b = 0 ∧ f (r * s - s * r) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ f a b r s ha hb
    simp [ha, hb]
  · exact ⟨ℤ, ℤ, inferInstance, inferInstance, RingHom.id ℤ, 0, 0, 1,
      by simp, by simp, by simp⟩
  · refine ⟨Matrix (Fin 2) (Fin 2) ℤ, Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance,
      RingHom.id _, 0, 0, !![0, 0; 1, 0], !![1, 0; 0, 0], by simp, by simp, ?_⟩
    intro h
    have h10 := congrFun (congrFun h 1) 0
    simp at h10

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check02
