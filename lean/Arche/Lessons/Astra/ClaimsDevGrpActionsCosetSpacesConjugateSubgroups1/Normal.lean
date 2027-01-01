import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsCosetSpacesConjugateSubgroups1.Normal

abbrev A {G : Type*} [Group G] (H K : Subgroup G) :=
  {a : G // ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K}

theorem count {G : Type*} [Group G] [Finite G] (H K : Subgroup G) (a : A H K) :
    Nat.card (A H K) / Nat.card K = H.relIndex (Subgroup.normalizer H) := by
  -- Translating by the inverse of one conjugator identifies the set with the normalizer.
  let e : A H K ≃ Subgroup.normalizer H :=
    { toFun := fun b => ⟨b.val * a.val⁻¹, by
        apply Subgroup.mem_normalizer_iff''.mpr
        intro g
        rw [a.property ((b.val * a.val⁻¹)⁻¹ * g * (b.val * a.val⁻¹))]
        simpa [mul_assoc] using b.property g⟩
      invFun := fun u => ⟨u.val * a.val, by
        intro g
        have h := (Subgroup.mem_normalizer_iff''.mp u.property g).trans
          (a.property (u.val⁻¹ * g * u.val))
        simpa [mul_assoc] using h⟩
      left_inv := fun b => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  let f : H ≃ K :=
    { toFun := fun x => ⟨a.val⁻¹ * x.val * a.val, (a.property _).mp x.property⟩
      invFun := fun y => ⟨a.val * y.val * a.val⁻¹, (a.property _).mpr (by
        simp [mul_assoc])⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun y => Subtype.ext (by simp [mul_assoc]) }
  have h := Subgroup.relIndex_mul_card H (Subgroup.normalizer H)
  rw [inf_eq_left.mpr Subgroup.le_normalizer, Nat.card_congr f] at h
  rw [Nat.card_congr e, ← h, Nat.mul_div_cancel _ Nat.card_pos]

end Arche.Lessons.Astra.ClaimsDevGrpActionsCosetSpacesConjugateSubgroups1.Normal
