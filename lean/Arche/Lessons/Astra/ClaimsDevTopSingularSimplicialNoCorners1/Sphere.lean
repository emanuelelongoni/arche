import Arche.Lessons.Singular.Excision

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Sphere
open Arche.Lessons.Singular
open Pairs Chains Small Excision Function
noncomputable section

/-- Restore degree zero using the exact sequence of (Sⁿ,∅). -/
theorem ordinary (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (HAbs ℤ (Sph (n+1)) 0 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (HAbs ℤ (Sph (n+1)) n ≃ₗ[ℤ] ℤ) ∧
    ∀ k, k ≠ 0 → k ≠ n → Subsingleton (HAbs ℤ (Sph (n+1)) k) := by
  let X := ↥(Sph (n+1))
  let A : Set X := ∅
  have emp := empty_sphere (R := ℤ) (X := ↥A)
  have sph := sphere (R := ℤ) (n+1)
  obtain ⟨δ,_,h₁,h₂,h₃,_⟩ := pairSequence (R := ℤ) A (none _) (none _) (none_le _)
    (into_none _ _) (sub_bij_red A)
  have low : Bijective (δ 0) := by
    have : Subsingleton (HRed ℤ X 1) := sph.2 1 (by omega)
    have : Subsingleton (HRed ℤ X 0) := sph.2 0 (by omega)
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h₂ 0 x).mp hx
      rw [Subsingleton.elim y 0,map_zero]
    · exact fun x => (h₃ 0 x).mp (Subsingleton.elim _ _)
  have higher (k : ℕ) (hk : k ≠ 0) : Nonempty (HAbs ℤ X k ≃ₗ[ℤ] HRed ℤ X (k+1)) := by
    have : Subsingleton (HRed ℤ A (k+1)) := emp.2 _ (by omega)
    have : Subsingleton (HRed ℤ A k) := emp.2 _ hk
    let g : HRed ℤ X (k+1) →ₗ[ℤ] HAbs ℤ X k :=
      inc (le_refl (all _)) (none_le (within ℤ A)) (k+1)
    suffices Bijective g from ⟨(LinearEquiv.ofBijective _ this).symm⟩
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h₁ (k+1) x).mp hx
      rw [Subsingleton.elim y 0,map_zero]
    · exact fun x => (h₂ k x).mp (Subsingleton.elim _ _)
  refine ⟨⟨(LinearEquiv.ofBijective _ low).trans emp.1.some⟩,
    ⟨(higher n (by omega)).some.trans sph.1.some⟩,?_⟩
  intro k hk he
  have := sph.2 (k+1) (by omega)
  exact (higher k hk).some.injective.subsingleton

end
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Sphere
