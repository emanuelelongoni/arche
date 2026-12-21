import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Cosets.CoreFamily
open MulAction
variable {G : Type*} [Group G]

theorem certificate (H : Subgroup G) :
    H.normalCore ≤ H ∧ H.normalCore.Normal ∧
    ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore := by
  -- s1. Each test is membership in the preimage under conjugation.
  have family : H.normalCore = ⨅ b : G, H.comap (MulAut.conj b).toMonoidHom := by
    ext x
    rw [Subgroup.mem_iInf]
    rfl
  have s1 : H.normalCore ≤ H := fun x hx => by simpa using hx 1
  -- s2. Reindex the inverse conjugators b by b*x.
  have invariant (x y : G) : x*y*x⁻¹ ∈ H.normalCore ↔ y ∈ H.normalCore := by
    constructor
    · intro h b
      simpa [mul_assoc] using h (b*x⁻¹)
    · intro h b
      simpa [mul_assoc] using h (b*x)
  have s2 : H.normalCore.Normal := ⟨fun y h x => (invariant x y).mpr h⟩
  refine ⟨s1,s2,?_⟩
  intro N hn sub
  rw [family]
  exact le_iInf fun b y hy => sub (hn.conj_mem y hy b)

end Arche.Lessons.Cosets.CoreFamily
