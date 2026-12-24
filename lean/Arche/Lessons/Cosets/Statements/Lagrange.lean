import Mathlib

namespace Arche.Lessons.Cosets.Statements.Lagrange

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The distinct left translates of the subgroup, viewed as subsets of the group. -/
def LeftCosets (H : Subgroup G) : Set (Set G) :=
  Set.range fun a : G => a • (H : Set G)

/-- The distinct right translates of the subgroup, viewed as subsets of the group. -/
def RightCosets (H : Subgroup G) : Set (Set G) :=
  Set.range fun a : G => MulOpposite.op a • (H : Set G)

private theorem card_range_eq_index (H : Subgroup G) (f : G → Set G)
    (hf : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ H) :
    Nat.card (Set.range f) = H.index := by
  let label : G ⧸ H → Set.range f :=
    Quotient.lift (fun a => ⟨f a, ⟨a, rfl⟩⟩) fun a b hab =>
      Subtype.ext ((hf a b).mpr (QuotientGroup.leftRel_apply.mp hab))
  have hlabel : Function.Bijective label := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with
      | _ a =>
        induction y using QuotientGroup.induction_on with
        | _ b =>
          intro hab
          exact QuotientGroup.eq.mpr ((hf a b).mp (congrArg Subtype.val hab))
    · rintro ⟨S, ⟨a, rfl⟩⟩
      exact ⟨QuotientGroup.mk a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective label hlabel).symm

/-- Source: grp.cosets.lagrange. Left congruence, its coset classes, and the finite
counts of both left and right cosets. -/
theorem lagrange [Finite G] (H : Subgroup G) :
    Equivalence (fun a b : G => a⁻¹ * b ∈ H) ∧
    (∀ a : G, {b : G | a⁻¹ * b ∈ H} = a • (H : Set G)) ∧
    (∀ a b : G, a⁻¹ * b ∈ H ↔ a • (H : Set G) = b • (H : Set G)) ∧
    Nat.card G = Nat.card (LeftCosets H) * Nat.card H ∧
    Nat.card H ∣ Nat.card G ∧
    Nat.card (LeftCosets H) = Nat.card G / Nat.card H ∧
    Nat.card (RightCosets H) = Nat.card G / Nat.card H := by
  have leftEq (a b : G) : a • (H : Set G) = b • (H : Set G) ↔ a⁻¹ * b ∈ H :=
    leftCoset_eq_iff H
  have leftCount : Nat.card (LeftCosets H) = H.index :=
    card_range_eq_index H _ leftEq
  have rightCount : Nat.card (RightCosets H) = H.index := by
    let f : G → Set G := fun a => MulOpposite.op a⁻¹ • (H : Set G)
    have hrange : RightCosets H = Set.range f := by
      ext S
      change (∃ a : G, MulOpposite.op a • (H : Set G) = S) ↔ ∃ a : G, f a = S
      exact ⟨fun ⟨a, ha⟩ => ⟨a⁻¹, by simpa [f] using ha⟩, fun ⟨a, ha⟩ => ⟨a⁻¹, ha⟩⟩
    rw [hrange]
    apply card_range_eq_index H
    intro a b
    change MulOpposite.op a⁻¹ • (H : Set G) = MulOpposite.op b⁻¹ • (H : Set G) ↔
      a⁻¹ * b ∈ H
    rw [rightCoset_eq_iff H]
    simpa only [inv_inv, mul_inv_rev] using
      (H.inv_mem_iff (x := a⁻¹ * b))
  exact ⟨⟨fun a => (leftEq a a).mp rfl,
      fun {a b} h => (leftEq b a).mp ((leftEq a b).mpr h).symm,
      fun {a b c} hab hbc => (leftEq a c).mp (((leftEq a b).mpr hab).trans ((leftEq b c).mpr hbc))⟩,
    fun a => Set.ext fun b => (mem_leftCoset_iff a).symm,
    fun a b => (leftEq a b).symm,
    leftCount.symm ▸ H.index_mul_card.symm,
    ⟨H.index, H.card_mul_index.symm⟩,
    leftCount.trans H.index_eq_card_div,
    rightCount.trans H.index_eq_card_div⟩

end Arche.Lessons.Cosets.Statements.Lagrange
