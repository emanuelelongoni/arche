import Mathlib

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Maps

open Subgroup

def α (m n : ℕ) : Equiv.Perm (ZMod m × ZMod n) where
  toFun z := (z.1 + 1,z.2)
  invFun z := (z.1 - 1,z.2)
  left_inv z := by simp
  right_inv z := by simp

section
variable {m n : ℕ} {t : ℤ}

theorem shift (i : ℕ) (z : ZMod m × ZMod n) :
    (α m n ^ i) z = (z.1 + i,z.2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (z.1 + i + 1,z.2) = _
    rw [Nat.cast_succ,add_assoc]

theorem zshift (i : ℤ) (z : ZMod m × ZMod n) :
    (α m n ^ i) z = (z.1 + i,z.2) := by
  cases i with
  | ofNat i => simpa using shift i z
  | negSucc i =>
    rw [zpow_negSucc]
    apply (α m n ^ (i+1)).injective
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,shift]
    simp
    exact Prod.ext (by dsimp only; ring) rfl

variable [NeZero n] (h : (t : ZMod m)^n = 1)

def β (h : (t : ZMod m)^n = 1) : Equiv.Perm (ZMod m × ZMod n) where
  toFun z := (t * z.1,z.2 + 1)
  invFun z := ((t : ZMod m)^(n-1) * z.1,z.2 - 1)
  left_inv z := by
    dsimp only
    rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (NeZero.pos n),h]
    simp
  right_inv z := by
    dsimp only
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (NeZero.pos n),h]
    simp

theorem iterate (j : ℕ) (z : ZMod m × ZMod n) :
    (β h ^ j) z = ((t : ZMod m)^j * z.1,z.2 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change ((t : ZMod m) * ((t : ZMod m)^j * z.1), z.2 + j + 1) = _
    rw [pow_succ',mul_assoc,add_assoc,Nat.cast_succ]

theorem conjugate : β h * α m n * (β h)⁻¹ = α m n ^ t := by
  apply Equiv.ext
  intro z
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,zshift]
  change ((t : ZMod m) * ((t : ZMod m)^(n-1) * z.1 + 1),z.2 - 1 + 1) = _
  rw [mul_add,← mul_assoc,← pow_succ',Nat.sub_add_cancel (NeZero.pos n),h]
  simp

theorem origin (i j : ℕ) :
    (α m n ^ i * β h ^ j) (0,0) = ((i : ZMod m),(j : ZMod n)) := by
  rw [Equiv.Perm.mul_apply,iterate,shift]
  simp

end

theorem construction (m n : ℕ) [NeZero m] [NeZero n] (t : ℤ) (h : (t : ZMod m)^n = 1) :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ m = 1 ∧ b ^ n = 1 ∧
      b * a * b⁻¹ = a ^ t ∧ Function.Injective (fun z : Fin m × Fin n => a ^ z.1.val * b ^ z.2.val) ∧
      closure {a,b} = ⊤ := by
  let S : Set (Equiv.Perm (ZMod m × ZMod n)) := {α m n, β h}
  let H := closure S
  let a : H := ⟨α m n,subset_closure (by simp [S])⟩
  let b : H := ⟨β h,subset_closure (by simp [S])⟩
  refine ⟨H,inferInstance,a,b,?_,?_,Subtype.ext (conjugate h),?_,?_⟩
  · apply Subtype.ext
    change α m n ^ m = 1
    apply Equiv.ext
    intro z
    simp [shift]
  · apply Subtype.ext
    change β h ^ n = 1
    apply Equiv.ext
    intro z
    simp [iterate,h]
  · intro u v e
    have e' : α m n ^ u.1.val * β h ^ u.2.val = α m n ^ v.1.val * β h ^ v.2.val :=
      congrArg Subtype.val e
    have eq := DFunLike.congr_fun e' (0,0)
    rw [origin,origin,Prod.mk.injEq] at eq
    apply Prod.ext
    · apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt u.1.isLt, ZMod.val_natCast_of_lt v.1.isLt]
        using congrArg ZMod.val eq.1
    · apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt u.2.isLt, ZMod.val_natCast_of_lt v.2.isLt]
        using congrArg ZMod.val eq.2
  · have eq : ({a,b} : Set H) = H.subtype ⁻¹' S := by
      ext z
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_preimage,S,Subtype.ext_iff]
      rfl
    rw [eq]
    exact closure_preimage_eq_top S

end Arche.Lessons.Astra.FreeWordsAndRelations1.Maps
