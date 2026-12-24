import Mathlib
import Arche.Lessons.Cosets.QuotientGroup

namespace Arche.Lessons.Cosets.Statements.CompatiblePartitionIsNormalCosets

open Arche.Lessons.Cosets.QuotientGroup (MultiplicationCompatible quotientIdentityBlock compatibleIdentityBlockNormal compatibleBlocksAreNormalCosets)

open Subgroup
open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.compatible-partition-is-normal-cosets. -/
theorem compatiblePartitionIsNormalCosets :
    (∀ (N : Subgroup G) [N.Normal],
      (∀ a b : G, QuotientGroup.leftRel N a b ↔ b ∈ a • (N : Set G)) ∧
      ∃ compat : MultiplicationCompatible (QuotientGroup.leftRel N),
        ∃ e : Quotient (QuotientGroup.leftRel N) ≃ (G ⧸ N),
          (∀ a : G, e (Quotient.mk _ a) = (a : G ⧸ N)) ∧
          ∀ x y, e (Quotient.map₂ (· * ·) (fun _ _ h _ _ k => compat h k) x y) = e x * e y) ∧
    (∀ R : Setoid G, MultiplicationCompatible R →
      ∃! N : Subgroup G, N.Normal ∧ (∀ x : G, x ∈ N ↔ R.r x 1) ∧
        ∀ a b : G, (R.r a b ↔ b ∈ a • (N : Set G)) ∧ (R.r a b ↔ b ∈ op a • (N : Set G))) := by
  constructor
  · intro N _
    have rel (a b : G) : QuotientGroup.leftRel N a b ↔ b ∈ a • (N : Set G) :=
      QuotientGroup.leftRel_apply.trans (mem_leftCoset_iff a).symm
    have compat : MultiplicationCompatible (QuotientGroup.leftRel N) := by
      intro a a' b b' ha hb
      apply QuotientGroup.leftRel_apply.mpr
      exact QuotientGroup.eq.mp (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp ha),
          QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hb)])
    refine ⟨rel, compat, Equiv.refl _, fun _ => rfl, ?_⟩
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rfl
  · intro R compatible
    let N := quotientIdentityBlock R compatible
    obtain ⟨normal, left⟩ := compatibleBlocksAreNormalCosets R compatible
    refine ⟨N, ⟨normal, fun _ => Iff.rfl, fun a b => ⟨left a b, ?_⟩⟩, ?_⟩
    · simpa only [← eq_cosets_of_normal N normal] using left a b
    · intro H h
      ext x
      exact h.2.1 x

end Arche.Lessons.Cosets.Statements.CompatiblePartitionIsNormalCosets
