import Mathlib

namespace Arche.Lessons.Cosets.Statements.CompatiblePartitionIsNormalCosets

open Subgroup
open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private def MultiplicationCompatible {M : Type*} [Monoid M] (R : Setoid M) : Prop :=
  ∀ ⦃a a' b b' : M⦄, R.r a a' → R.r b b' → R.r (a * b) (a' * b')

private def quotientIdentityBlock (R : Setoid G) (compatible : MultiplicationCompatible R) : Subgroup G where
  carrier := {x | R.r x 1}
  one_mem' := R.refl 1
  mul_mem' {x y} hx hy := by
    exact (mul_one (1 : G)) ▸ compatible hx hy
  inv_mem' {x} hx := by
    apply R.symm
    simpa only [inv_mul_cancel, mul_one] using compatible (R.refl x⁻¹) hx

private theorem compatibleIdentityBlockNormal (R : Setoid G) (compatible : MultiplicationCompatible R) :
    (quotientIdentityBlock R compatible).Normal where
  conj_mem x hx g := by
    have left := compatible (R.refl g) (show R.r x 1 from hx)
    have both := compatible left (R.refl g⁻¹)
    change R.r (g * x * g⁻¹) 1
    simpa only [mul_one, mul_inv_cancel] using both

private theorem compatibleBlocksAreNormalCosets (R : Setoid G) (compatible : MultiplicationCompatible R) :
    let H := quotientIdentityBlock R compatible
    H.Normal ∧ ∀ a b, R.r a b ↔ b ∈ a • (H : Set G) := by
  intro H
  refine ⟨compatibleIdentityBlockNormal R compatible, fun a b => ?_⟩
  rw [mem_leftCoset_iff]
  change R.r a b ↔ R.r (a⁻¹ * b) 1
  constructor
  · intro h
    apply R.symm
    simpa only [inv_mul_cancel] using compatible (R.refl a⁻¹) h
  · intro h
    apply R.symm
    simpa only [mul_inv_cancel_left, mul_one] using compatible (R.refl a) h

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
