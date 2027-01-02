import Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Dihedral

open Arche.Lessons.Linear.AffineLineSubgroups DihedralGroup
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev D := liftU (rootsU 5 2)

theorem member (g : G 5) : g ∈ D ↔ (mult g).val = 1 ∨ (mult g).val = 4 := by
  have h : ∀ c : (ZMod 5)ˣ, c^2 = 1 ↔ c.val = 1 ∨ c.val = 4 := by decide
  exact h (mult g)

def realise : DihedralGroup 5 → D
  | r i => ⟨Affine.f 1 i, (member _).mpr (.inl rfl)⟩
  | sr i => ⟨Affine.f (-1) (-i), (member _).mpr (.inr (show (-1 : ZMod 5) = 4 by decide))⟩

def read (g : D) : DihedralGroup 5 :=
  if (mult g.val).val = 1 then r g.val.left.toAdd else sr (-g.val.left.toAdd)

def iso : DihedralGroup 5 ≃* D where
  toFun := realise
  invFun := read
  left_inv := by
    rintro (i|i)
    · change (if (1:ZMod 5) = 1 then r i else sr (-i)) = _
      simp
    · change (if (-1:ZMod 5) = 1 then r (-i) else sr (- -i)) = _
      rw [ite_eq_right (by decide),neg_neg]
  right_inv := by
    intro g
    apply Subtype.ext
    unfold read
    split
    · next h => exact SemidirectProduct.ext rfl (Units.ext h.symm)
    · next h =>
      have he := ((member g.val).mp g.property).resolve_left h
      change Affine.f (-1) (- -g.val.left.toAdd) = _
      rw [neg_neg]
      exact SemidirectProduct.ext rfl (Units.ext ((show (-1:ZMod 5) = 4 by decide).trans he.symm))
  map_mul' := by
    rintro (i|i) (j|j) <;> apply Subtype.ext <;>
      simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr, Subgroup.coe_mul,realise,Affine.prod,
        one_mul,mul_one,neg_mul_neg,Units.val_neg,Units.val_one] <;>
      congr 1 <;> ring

def Claim : Prop :=
  (∀ g : G 5, g ∈ D ↔ (mult g).val = 1 ∨ (mult g).val = 4) ∧
  Nat.card D = 10 ∧ Nonempty (D ≃* DihedralGroup 5)

theorem certificate : Claim :=
  ⟨member, (Nat.card_congr iso.symm.toEquiv).trans DihedralGroup.nat_card, ⟨iso.symm⟩⟩

end
end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Dihedral
