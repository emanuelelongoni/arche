import Mathlib

namespace Arche.Lessons.ExactSequences.FalseSplit

open Function

noncomputable section

abbrev C := ℕ →₀ ZMod 2
abbrev B := ℤ × C

private def reindex : Option ℕ ≃ ℕ where
  toFun := fun x => x.elim 0 Nat.succ
  invFun := fun n => Nat.casesOn n none some
  left_inv := by rintro (_|n) <;> rfl
  right_inv := by rintro (_|n) <;> rfl

private def separate : (Option ℕ →₀ ZMod 2) ≃ₗ[ℤ] ZMod 2 × C where
  toEquiv := Finsupp.optionEquiv
  map_add' := by
    intro x y
    refine Prod.ext rfl ?_
    apply Finsupp.ext
    intro n
    rfl
  map_smul' := by
    intro r x
    refine Prod.ext rfl ?_
    apply Finsupp.ext
    intro n
    rfl

def shift : (ZMod 2 × C) ≃ₗ[ℤ] C :=
  separate.symm.trans (Finsupp.domLCongr reindex)

def inclusion : ℤ →ₗ[ℤ] B where
  toFun n := (2*n,0)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp [mul_left_comm]

def reduction : B →ₗ[ℤ] ZMod 2 × C where
  toFun b := (b.1,b.2)
  map_add' := by intros; simp
  map_smul' := by intros; simp [zsmul_eq_mul]

/-- mod.exact.false-split.witness. The middle term is literally the product. -/
theorem obstruction :
    Injective inclusion ∧ Exact inclusion (shift.toLinearMap.comp reduction) ∧
    Surjective (shift.toLinearMap.comp reduction) ∧
    ¬ ∃ r : B →ₗ[ℤ] ℤ, ∀ n, r (inclusion n) = n := by
  have i : Injective inclusion := by
    intro a b h
    have hh : 2*a = 2*b := congrArg Prod.fst h
    omega
  have e : Exact inclusion reduction := by
    rintro ⟨n,c⟩
    change ((n : ZMod 2),c) = (0,0) ↔ ∃ k : ℤ, (2*k,(0:C)) = (n,c)
    rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨k,hk⟩,rfl⟩
      exact ⟨k,Prod.ext hk.symm rfl⟩
    · rintro ⟨k,hk⟩
      exact ⟨⟨k,(congrArg Prod.fst hk).symm⟩,(congrArg Prod.snd hk).symm⟩
  have p : Surjective reduction := by
    rintro ⟨z,c⟩
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(n,c),rfl⟩
  refine ⟨i, fun b => ?_, shift.surjective.comp p, ?_⟩
  · change shift (reduction b) = 0 ↔ _
    rw [map_eq_zero_iff _ shift.injective, e]
  · rintro ⟨r,hr⟩
    have h := hr 1
    have two : inclusion 1 = (1,0) + (1,0) := by norm_num [inclusion]
    rw [two,map_add] at h
    omega

end
end Arche.Lessons.ExactSequences.FalseSplit
