import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Shared
import Arche.Lessons.CertFour.LinIwasawa.Blocks

namespace Arche.Lessons.CertFour.LinIwasawa.TwoTransitive

open MulAction Shared
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

theorem exists_other (h2 : ∃ x y : X, x ≠ y) (x : X) : ∃ y, x ≠ y := by
  obtain ⟨a, b, hab⟩ := h2
  by_cases h : x = a
  · exact ⟨b, h ▸ hab⟩
  · exact ⟨a, h⟩

/-- A two-transitive action is transitive. -/
theorem transitive (h : TwoTransitive G X) : Transitive G X := by
  intro x x'
  obtain ⟨y, hy⟩ := exists_other h.1 x
  obtain ⟨y', hy'⟩ := exists_other h.1 x'
  obtain ⟨g, hg, -⟩ := h.2 x y x' y' hy hy'
  exact ⟨g, hg⟩

/-- Source:
grp.linear.two-transitive-action-is-primitive.proof-intersect-a-block-with-its-translate. -/
theorem byTranslate (h : TwoTransitive G X) : Primitive G X := by
  have : Nonempty X := h.1.elim fun x _ => ⟨x⟩
  refine ⟨h.1, transitive h, fun B => ⟨fun hB => ?_, block_trivial G⟩⟩
  obtain ⟨x, hx⟩ := hB.1
  by_cases hs : ∃ y ∈ B, x ≠ y
  · obtain ⟨y, hy, hxy⟩ := hs
    refine Or.inr (Set.eq_univ_of_forall fun z => ?_)
    by_cases hz : x = z
    · exact hz ▸ hx
    obtain ⟨g, hgx, hgy⟩ := h.2 x y x z hxy hz
    have hgB : g • B = B := hB.eq_of_mem (Set.mem_smul_set.2 ⟨x, hx, hgx⟩) hx
    rw [← hgB]
    exact Set.mem_smul_set.2 ⟨y, hy, hgy⟩
  · push Not at hs
    exact Or.inl ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => (hs y hy).symm⟩⟩

/-- In a two-transitive action the stabiliser of a point is maximal. -/
theorem stabiliser_maximal (h : TwoTransitive G X) (x : X) : IsCoatom (stabilizer G x) := by
  constructor
  · obtain ⟨y, hy⟩ := exists_other h.1 x
    obtain ⟨g, hg⟩ := transitive h x y
    exact fun ht => hy ((mem_stabilizer_iff.1 (ht ▸ Subgroup.mem_top g)).symm.trans hg)
  · intro H hlt
    obtain ⟨t, htH, ht⟩ := exists_mem_notMem_of_lt hlt
    refine (Subgroup.eq_top_iff' H).2 fun g => ?_
    by_cases hg : g • x = x
    · exact hlt.le hg
    obtain ⟨k, hkx, hk⟩ := h.2 x (t • x) x (g • x) (fun e => ht e.symm) (fun e => hg e.symm)
    -- `(k t)⁻¹ g` fixes `x`
    have hfix : (k * t)⁻¹ * g ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, ← hk, ← mul_smul k t, inv_smul_smul]
    have hkH : k ∈ H := hlt.le hkx
    have := H.mul_mem (H.mul_mem hkH htH) (hlt.le hfix)
    rwa [mul_inv_cancel_left] at this

/-- Source:
grp.linear.normal-subgroups-of-primitive-groups.proof-two-transitive-through-the-stabiliser. -/
theorem byStabiliser (h : TwoTransitive G X) : Primitive G X := by
  obtain ⟨x, -⟩ := h.1
  exact ((Blocks.blocksAreOrbitsOfOvergroups (transitive h) x).2.2.2 h.1).2
    (stabiliser_maximal h x)

end Arche.Lessons.CertFour.LinIwasawa.TwoTransitive
