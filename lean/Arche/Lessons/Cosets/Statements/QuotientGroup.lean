import Mathlib

namespace Arche.Lessons.Cosets.Statements.QuotientGroup

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]


private theorem cosetProduct (N : Subgroup G) [normal : N.Normal] (a b : G) :
    (a • (N : Set G)) * (b • (N : Set G)) = (a * b) • (N : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    have qy : (a : G ⧸ N) = y := QuotientGroup.eq.mpr ((mem_leftCoset_iff a).mp hy)
    have qz : (b : G ⧸ N) = z := QuotientGroup.eq.mpr ((mem_leftCoset_iff b).mp hz)
    apply (mem_leftCoset_iff _).mpr
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, qy, qz]
  · intro hx
    refine Set.mem_mul.mpr ⟨a, by simpa using mem_leftCoset a N.one_mem, a⁻¹ * x, ?_, by simp⟩
    apply (mem_leftCoset_iff b).mpr
    simpa only [mul_inv_rev, mul_assoc] using (mem_leftCoset_iff (a*b)).mp hx

private theorem quotientCosetEqualIffRightFactor (N : Subgroup G) [N.Normal] (a b : G) :
    ((a : G ⧸ N) = b ↔ a⁻¹ * b ∈ N) ∧
    ((a : G ⧸ N) = b ↔ ∃ n ∈ N, b = a * n) := by
  have eq := (_root_.QuotientGroup.eq (s := N) (a := a) (b := b))
  refine ⟨eq, eq.trans ⟨?_, ?_⟩⟩
  · intro h
    exact ⟨a⁻¹ * b, h, (mul_inv_cancel_left a b).symm⟩
  · rintro ⟨n, hn, rfl⟩
    rwa [inv_mul_cancel_left]

/-- Source: grp.cosets.quotient-group. -/
theorem quotientGroup (N : Subgroup G) [N.Normal] :
    (∀ a b : G, (a : G ⧸ N) * (b : G ⧸ N) = ((a * b : G) : G ⧸ N) ∧
      (a • (N : Set G)) * (b • (N : Set G)) = (a * b) • (N : Set G)) ∧
    (∀ a b c : G ⧸ N, (a * b) * c = a * (b * c)) ∧
    (∀ x : G ⧸ N, 1 * x = x ∧ x * 1 = x ∧ x⁻¹ * x = 1 ∧ x * x⁻¹ = 1) ∧
    (((1 : G) : G ⧸ N) = 1) ∧
    (∀ a : G, (a : G ⧸ N)⁻¹ = ((a⁻¹ : G) : G ⧸ N) ∧
      ∀ k : ℤ, (a : G ⧸ N) ^ k = ((a ^ k : G) : G ⧸ N)) ∧
    (Cardinal.mk (G ⧸ N) = Cardinal.mk (Set.range fun a : G => a • (N : Set G))) ∧
    (Finite G → Finite (G ⧸ N) ∧ Nat.card (G ⧸ N) = Nat.card G / Nat.card N) ∧
    (∀ a b : G, ((a : G ⧸ N) = b ↔ a⁻¹ * b ∈ N) ∧
      ((a : G ⧸ N) = b ↔ ∃ n ∈ N, b = a * n)) ∧
    (∀ a : G, (a : G ⧸ N) = 1 ↔ a ∈ N) ∧
    (∀ {A : Type*} [AddGroup A] (H : AddSubgroup A) [H.Normal],
      (∀ a b : A, (a : A ⧸ H) + (b : A ⧸ H) = ((a + b : A) : A ⧸ H)) ∧
      (((0 : A) : A ⧸ H) = 0) ∧ (∀ a : A, -(a : A ⧸ H) = ((-a : A) : A ⧸ H))) := by
  refine ⟨fun a b => ⟨(QuotientGroup.mk_mul N a b).symm, cosetProduct N a b⟩,
    mul_assoc, fun x => ⟨one_mul x, mul_one x, inv_mul_cancel x, mul_inv_cancel x⟩,
    QuotientGroup.mk_one N, fun a => ⟨(QuotientGroup.mk_inv N a).symm,
      fun k => (QuotientGroup.mk_zpow N a k).symm⟩, ?_, ?_,
    quotientCosetEqualIffRightFactor N, QuotientGroup.eq_one_iff, ?_⟩
  · let e : (G ⧸ N) ≃ Set.range (fun a : G => a • (N : Set G)) :=
      Equiv.ofBijective
        (Quotient.lift (fun a : G => (⟨a • (N : Set G), a, rfl⟩ :
          Set.range (fun a : G => a • (N : Set G))))
          (fun a b h => Subtype.ext ((leftCoset_eq_iff N).mpr (QuotientGroup.leftRel_apply.mp h))))
        ⟨by
          intro a b
          obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N a
          obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N b
          intro h
          apply QuotientGroup.eq.mpr
          exact (leftCoset_eq_iff N).mp (congrArg Subtype.val h),
        by
          rintro ⟨_, a, rfl⟩
          exact ⟨(a : G ⧸ N), rfl⟩⟩
    exact Cardinal.mk_congr e
  · intro finite
    let := finite
    exact ⟨inferInstance, N.index_eq_card_div⟩
  · intro A _ H _
    exact ⟨fun a b => (QuotientAddGroup.mk_add H a b).symm, QuotientAddGroup.mk_zero H,
      fun a => (QuotientAddGroup.mk_neg H a).symm⟩

end Arche.Lessons.Cosets.Statements.QuotientGroup
