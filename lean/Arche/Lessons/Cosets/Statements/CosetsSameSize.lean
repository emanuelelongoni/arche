import Mathlib

namespace Arche.Lessons.Cosets.Statements.CosetsSameSize

open MulOpposite
open scoped Pointwise Cardinal

variable {G : Type*} [Group G]

/-- Source: grp.cosets.cosets-same-size. The stated translations are equivalences and
preserve cardinality, including the finite count when the subgroup is finite. -/
theorem cosetsSameSize (H : Subgroup G) (g : G) :
    (∃ e : H ≃ ↥(g • (H : Set G)), ∀ h : H, (e h : G) = g * h) ∧
    (∃ e : H ≃ ↥(op g • (H : Set G)), ∀ h : H, (e h : G) = h * g) ∧
    Cardinal.mk ↥(g • (H : Set G)) = Cardinal.mk H ∧
    Cardinal.mk ↥(op g • (H : Set G)) = Cardinal.mk H ∧
    (Finite H → Nat.card ↥(g • (H : Set G)) = Nat.card H ∧
      Nat.card ↥(op g • (H : Set G)) = Nat.card H) := by
  let left : H ≃ ↥(g • (H : Set G)) :=
    { toFun := fun h => ⟨g * h, mem_leftCoset g h.property⟩
      invFun := fun x => ⟨g⁻¹ * x, (mem_leftCoset_iff g).mp x.property⟩
      left_inv := fun h => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  let right : H ≃ ↥(op g • (H : Set G)) :=
    { toFun := fun h => ⟨h * g, mem_rightCoset g h.property⟩
      invFun := fun x => ⟨x * g⁻¹, (mem_rightCoset_iff g).mp x.property⟩
      left_inv := fun h => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  exact ⟨⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩, Cardinal.mk_congr left.symm,
    Cardinal.mk_congr right.symm, fun _ => ⟨Nat.card_congr left.symm, Nat.card_congr right.symm⟩⟩

end Arche.Lessons.Cosets.Statements.CosetsSameSize
