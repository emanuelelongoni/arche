import Mathlib

namespace Arche.Lessons.Cosets.Statements.AbelianAllNormal

open Subgroup

/-- Source: grp.cosets.abelian-all-normal. -/
theorem normalSubgroupsForFree (G : Type*) [Group G] :
    (⊥ : Subgroup G).Normal ∧ (⊤ : Subgroup G).Normal ∧
    (∀ H : Subgroup G, (∀ x ∈ H, ∀ g : G, g * x = x * g) → H.Normal) ∧
    (center G).Normal ∧ (∀ H : Subgroup G, H ≤ center G → H.Normal) ∧
    ((∀ g x : G, g * x = x * g) → ∀ H : Subgroup G, H.Normal) := by
  have central (H : Subgroup G) (commutes : ∀ x ∈ H, ∀ g : G, g * x = x * g) :
      H.Normal := by
    constructor
    intro x hx g
    simpa [commutes x hx g] using hx
  have inside (H : Subgroup G) (leCenter : H ≤ center G) : H.Normal :=
    central H (fun x hx => mem_center_iff.mp (leCenter hx))
  exact ⟨inferInstance, inferInstance, central, inside _ le_rfl, inside,
    fun commutes H => central H (fun x _ g => commutes g x)⟩

end Arche.Lessons.Cosets.Statements.AbelianAllNormal
