import Arche.Lessons.First.W7Embeddings.EgCount

/-! The four automorphisms of `ℚ(√2, √3)`, one for each pair of signs, from the certified
`fld.embeddings.eg-count`. Used for the refutation in `FalseSymmetric` and in `ThreePairs`. -/

namespace Arche.Lessons.First.W7Symmetry.SharedSigns

open W7Embeddings.EgCount

theorem incl_injective : Function.Injective incl := incl.toRingHom.injective

theorem incl_sign (ε : ℤˣ) (x : L) : incl (((ε : ℤ) : L) * x) = ((ε : ℤ) : ℂ) * ((x : ℝ) : ℂ) := by
  rw [map_mul, map_intCast, incl_apply]

/-- For all signs `ε`, `δ` there is exactly one automorphism with `√2 ↦ ε√2` and `√3 ↦ δ√3`. -/
theorem all_signs (ε δ : ℤˣ) :
    ∃! σ : L ≃ₐ[ℚ] L, σ s2 = ((ε : ℤ) : L) * s2 ∧ σ s3 = ((δ : ℤ) : L) * s3 := by
  have eqv (σ : L ≃ₐ[ℚ] L) : (σ s2 = ((ε : ℤ) : L) * s2 ∧ σ s3 = ((δ : ℤ) : L) * s3) ↔
      (incl.comp (σ : L →ₐ[ℚ] L) s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ) ∧
        incl.comp (σ : L →ₐ[ℚ] L) s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) :=
    and_congr (by rw [← incl_injective.eq_iff, incl_sign]; rfl)
      (by rw [← incl_injective.eq_iff, incl_sign]; rfl)
  obtain ⟨τ, hτ, huniq⟩ := W7Embeddings.EgCount.all_signs ε δ
  obtain ⟨σ, rfl⟩ := automorphisms.2 τ
  exact ⟨σ, (eqv σ).mpr hτ, fun σ' h => automorphisms.1 (huniq _ ((eqv σ').mp h))⟩

/-- Every automorphism changes the signs of `√2` and `√3`. -/
theorem signs (σ : L ≃ₐ[ℚ] L) :
    ∃ ε δ : ℤˣ, σ s2 = ((ε : ℤ) : L) * s2 ∧ σ s3 = ((δ : ℤ) : L) * s3 := by
  obtain ⟨e, h2, h3⟩ := W7Embeddings.EgCount.signs (incl.comp (σ : L →ₐ[ℚ] L))
  exact ⟨e.1, e.2, incl_injective ((show _ = _ from h2).trans (incl_sign _ s2).symm),
    incl_injective ((show _ = _ from h3).trans (incl_sign _ s3).symm)⟩

theorem card : Nat.card (L ≃ₐ[ℚ] L) = 4 := by
  rw [Nat.card_congr (Equiv.ofBijective _ automorphisms), card_L]

end Arche.Lessons.First.W7Symmetry.SharedSigns
