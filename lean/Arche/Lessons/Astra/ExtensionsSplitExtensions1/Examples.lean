import Mathlib

namespace Arche.Lessons.Astra.ExtensionsSplitExtensions1.Examples

open Equiv

abbrev S3 := Equiv.Perm (Fin 3)
abbrev C2 := Multiplicative (ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)

def productExtension : GroupExtension S3 (S3 × C2) C2 where
  inl := MonoidHom.inl S3 C2
  rightHom := MonoidHom.snd S3 C2
  inl_injective := fun _ _ h => congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨x,y⟩
    change (∃ z, (z,(1 : C2)) = (x,y)) ↔ y = 1
    simp [eq_comm]
  rightHom_surjective := fun x => ⟨(1,x),rfl⟩

def plain : productExtension.Splitting :=
  ⟨MonoidHom.inr S3 C2, fun _ => rfl⟩

def skew : productExtension.Splitting where
  toFun x := (if x = 1 then 1 else swap 0 1,x)
  map_one' := by simp
  map_mul' := by decide +kernel
  rightInverse_rightHom := fun _ => rfl

lemma plain_action : plain.conjAct = 1 := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro g
  apply productExtension.inl_injective
  change productExtension.inl (productExtension.conjAct (plain x) g) = productExtension.inl g
  rw [GroupExtension.inl_conjAct_comm]
  change ((1,x) : S3 × C2) * (g,1) * (1,x)⁻¹ = (g,1)
  simp

lemma skew_action (g : S3) :
    skew.conjAct (Multiplicative.ofAdd 1) g = swap 0 1 * g * swap 0 1 := by
  apply productExtension.inl_injective
  change productExtension.inl (productExtension.conjAct (skew _) g) = _
  rw [GroupExtension.inl_conjAct_comm]
  change ((swap 0 1,Multiplicative.ofAdd 1) : S3 × C2) * (g,1) *
    (swap 0 1,Multiplicative.ofAdd 1)⁻¹ = (swap 0 1 * g * swap 0 1,1)
  simp

theorem dependence : ∃ S : GroupExtension S3 (S3 × C2) C2,
    ∃ s t : S.Splitting, s.conjAct = 1 ∧ s.conjAct ≠ t.conjAct := by
  refine ⟨productExtension,plain,skew,plain_action,?_⟩
  intro e
  have h := skew_action (swap 1 2)
  rw [← e,plain_action] at h
  exact absurd h (by decide +kernel)

def inverseAut : MulAut C3 where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := by intro x y; rw [mul_inv_rev,mul_comm]

def inversion : C2 →* MulAut C3 where
  toFun x := if x = 1 then 1 else inverseAut
  map_one' := by simp
  map_mul' := by
    intro x y
    apply MulEquiv.ext
    intro g
    revert x y g
    decide +kernel

theorem converse : ∃ S : GroupExtension C3 (C3 ⋊[inversion] C2) C2,
    Nonempty S.Splitting ∧ ¬ Nonempty ((C3 ⋊[inversion] C2) ≃* C3 × C2) := by
  refine ⟨SemidirectProduct.toGroupExtension inversion,⟨SemidirectProduct.inr_splitting _⟩,?_⟩
  rintro ⟨e⟩
  let a : C3 ⋊[inversion] C2 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b : C3 ⋊[inversion] C2 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have h : a * b = b * a := e.injective (by rw [map_mul,map_mul,mul_comm])
  have bad : (a * b).left ≠ (b * a).left := by unfold a b; decide +kernel
  exact bad (congrArg SemidirectProduct.left h)

end Arche.Lessons.Astra.ExtensionsSplitExtensions1.Examples
