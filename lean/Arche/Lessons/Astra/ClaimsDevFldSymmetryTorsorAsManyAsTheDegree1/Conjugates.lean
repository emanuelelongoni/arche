import Mathlib

open Polynomial IntermediateField

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Conjugates

/-- Embeddings of the cyclotomic field carry the generator to exactly the
primitive roots. Restricting them to the sum with its inverse gives all roots. -/
theorem roots (n : ℕ) (hn : 3 ≤ n) (ζ : ℂ) (hz : IsPrimitiveRoot ζ n) (z : ℂ) :
    Polynomial.aeval z (minpoly ℚ (ζ + ζ⁻¹)) = 0 ↔
      ∃ k : ℕ, k < n ∧ Nat.Coprime k n ∧ z = ζ^k + (ζ^k)⁻¹ := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have mem : ζ ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
  let ξ : K := ⟨ζ, mem⟩
  have split : ∀ s ∈ ({ζ} : Set ℂ), IsIntegral ℚ s ∧
      ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
    rintro s (rfl : s = ζ)
    refine ⟨minpoly.ne_zero_iff.mp ?_, IsAlgClosed.splits _⟩
    rw [← cyclotomic_eq_minpoly_rat hz hn']
    exact cyclotomic_ne_zero _ _
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits_of_aeval split
      (K.add_mem mem (K.inv_mem mem)) h
    change φ (ξ + ξ⁻¹) = z at hφ
    have hξ : IsPrimitiveRoot ξ n :=
      (IsPrimitiveRoot.map_iff_of_injective K.val.injective).mp hz
    obtain ⟨k, hk, hc, he⟩ := hz.isPrimitiveRoot_iff.mp (hξ.map_of_injective φ.injective)
    change ζ ^ k = φ ξ at he
    exact ⟨k, hk, hc, by rw [he, ← hφ, map_add, map_inv₀]⟩
  · rintro ⟨k, _, hc, rfl⟩
    have h : aeval (ζ^k) (minpoly ℚ ζ) = 0 := by
      rw [← cyclotomic_eq_minpoly_rat hz hn',
        cyclotomic_eq_minpoly_rat (hz.pow_of_coprime k hc) hn']
      exact minpoly.aeval _ _
    obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits_of_aeval split mem h
    change φ ξ = ζ ^ k at hφ
    change aeval (ζ ^ k + (ζ ^ k)⁻¹) (minpoly ℚ (K.val (ξ + ξ⁻¹))) = 0
    rw [← hφ, ← map_inv₀, ← map_add, minpoly.algHom_eq K.val K.val.injective,
      ← minpoly.algHom_eq φ φ.injective]
    exact minpoly.aeval _ _

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Conjugates
