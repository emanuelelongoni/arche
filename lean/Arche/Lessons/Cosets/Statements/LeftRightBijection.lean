import Mathlib

namespace Arche.Lessons.Cosets.Statements.LeftRightBijection

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The family of left cosets, with each coset represented by its underlying set. -/
abbrev LeftCosets (H : Subgroup G) := ↥(Set.range fun g : G => g • (H : Set G))

/-- The family of right cosets, with each coset represented by its underlying set. -/
abbrev RightCosets (H : Subgroup G) := ↥(Set.range fun g : G => op g • (H : Set G))

/-- Source: grp.cosets.left-right-bijection. Inversion identifies the two coset spaces
and their cardinals. -/
theorem leftRightBijection (H : Subgroup G) :
    (∀ g : G, (g • (H : Set G))⁻¹ = op g⁻¹ • (H : Set G)) ∧
    (∃ e : LeftCosets H ≃ RightCosets H, ∀ C : LeftCosets H,
      (e C : Set G) = (C : Set G)⁻¹) ∧
    Cardinal.mk (LeftCosets H) = Cardinal.mk (RightCosets H) := by
  have invLeft (g : G) : (g • (H : Set G))⁻¹ = op g⁻¹ • (H : Set G) := by
    ext x
    rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, ← mul_inv_rev]
    exact H.inv_mem_iff
  have invRight (g : G) : (op g • (H : Set G))⁻¹ = g⁻¹ • (H : Set G) := by
    have h := congrArg (fun S : Set G => S⁻¹) (invLeft g⁻¹)
    simpa only [inv_inv] using h.symm
  let e : LeftCosets H ≃ RightCosets H :=
    { toFun := fun ⟨C, hC⟩ => ⟨C⁻¹, by
        obtain ⟨g, rfl⟩ := hC
        exact ⟨g⁻¹, (invLeft g).symm⟩⟩
      invFun := fun ⟨C, hC⟩ => ⟨C⁻¹, by
        obtain ⟨g, rfl⟩ := hC
        exact ⟨g⁻¹, (invRight g).symm⟩⟩
      left_inv := fun C => Subtype.ext (inv_inv (C : Set G))
      right_inv := fun C => Subtype.ext (inv_inv (C : Set G)) }
  exact ⟨invLeft, ⟨e, fun _ => rfl⟩, Cardinal.mk_congr e⟩

end Arche.Lessons.Cosets.Statements.LeftRightBijection
