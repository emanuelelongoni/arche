import Arche.Lessons.Next.N1Factoring.Quartic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Fields

open Polynomial IntermediateField
open Arche.Lessons.Next.N1Factoring.Quartic (Factors one_factors one_iff quartic)

private theorem coordinates (z : ℂ) :
    z ∈ ℚ⟮Complex.I⟯ ↔ ∃ r s : ℚ, z = (r : ℂ) + s * Complex.I := by
  have hi : IsIntegral ℚ Complex.I :=
    ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by decide), by simp [Complex.I_sq]⟩
  change z ∈ (ℚ⟮Complex.I⟯).toSubalgebra ↔ _
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨0, 1, by simp⟩
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, s, rfl⟩ := hx
      obtain ⟨t, u, rfl⟩ := hy
      exact ⟨r + t, s + u, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨r, s, rfl⟩ := hx
      obtain ⟨t, u, rfl⟩ := hy
      exact ⟨r * t - s * u, r * u + s * t,
        by push_cast; linear_combination (s : ℂ) * u * Complex.I_sq⟩
  · rintro ⟨r, s, rfl⟩
    exact add_mem (Subalgebra.algebraMap_mem _ r) (mul_mem (Subalgebra.algebraMap_mem _ s)
      (Algebra.subset_adjoin (Set.mem_singleton _)))

private theorem criterion (K : Type*) [Field K] :
    Factors (X ^ 4 + 1 : K[X]) ↔ (∃ s : K, s ^ 2 = -1) ∨ ∃ b : K, 4 * b ^ 4 = 1 := by
  rw [one_factors, ← one_iff]
  apply or_congr
  · exact exists_congr fun _ => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · exact exists_congr fun _ => eq_comm

theorem fields :
    ¬ Factors (X ^ 4 + 1 : ℚ[X]) ∧ Factors (X ^ 4 + 1 : ℝ[X]) ∧
    Factors (X ^ 4 + 1 : Polynomial ℚ⟮Complex.I⟯) ∧ Factors (X ^ 4 + 1 : (ZMod 5)[X]) ∧
    (∀ z : ℂ, z ∈ ℚ⟮Complex.I⟯ ↔ ∃ r s : ℚ, z = (r : ℂ) + s * Complex.I) ∧
    (∀ (K : Type*) [Field K], Factors (X ^ 4 + 1 : K[X]) ↔
      (∃ s : K, s ^ 2 = -1) ∨ ∃ b : K, 4 * b ^ 4 = 1) ∧
    4 * (1 / Real.sqrt 2) ^ 4 = 1 ∧ (2 : ZMod 5) ^ 2 = -1 := by
  have hr : 4 * (1 / Real.sqrt 2) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hz : (2 : ZMod 5) ^ 2 = -1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨quartic.{0}.2.1, (criterion ℝ).mpr (.inr ⟨_, hr⟩), ?_,
    (criterion (ZMod 5)).mpr (.inl ⟨2, hz⟩), coordinates, criterion, hr, hz⟩
  apply (criterion _).mpr
  exact .inl ⟨AdjoinSimple.gen ℚ Complex.I, Subtype.ext Complex.I_sq⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Fields
