import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false

/-!
The two coordinate subgroups of a product of two groups, used by both proofs about them.
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.Shared

/-- `G × 1`, the set of the pairs `(g, e)`. -/
def leftFactor (G H : Type*) [Group G] [Group H] : Subgroup (G × H) where
  carrier := {p | ∃ g : G, p = (g, 1)}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
    exact ⟨g * g', Prod.ext rfl (one_mul 1)⟩
  inv_mem' := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, Prod.ext rfl inv_one⟩

/-- `1 × H`, the set of the pairs `(e, h)`. -/
def rightFactor (G H : Type*) [Group G] [Group H] : Subgroup (G × H) where
  carrier := {p | ∃ h : H, p = (1, h)}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨h * h', Prod.ext (one_mul 1) rfl⟩
  inv_mem' := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h⁻¹, Prod.ext inv_one rfl⟩

variable {G H : Type*} [Group G] [Group H]

theorem mem_leftFactor {p : G × H} : p ∈ leftFactor G H ↔ p.2 = 1 :=
  ⟨by rintro ⟨g, rfl⟩; rfl, fun e => ⟨p.1, Prod.ext rfl e⟩⟩

theorem mem_rightFactor {p : G × H} : p ∈ rightFactor G H ↔ p.1 = 1 :=
  ⟨by rintro ⟨g, rfl⟩; rfl, fun e => ⟨p.2, Prod.ext e rfl⟩⟩

end Arche.Lessons.GroupProofs.ProductsDirect3.Shared
