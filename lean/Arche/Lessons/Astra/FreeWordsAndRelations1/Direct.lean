import Mathlib

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Direct

@[ext] structure Pair {m n : ℕ} {t : ℤ} (h : (t : ZMod m) ^ n = 1) where
  x : ZMod m
  y : ZMod n

section Model
variable {m n : ℕ} {t : ℤ} (h : (t : ZMod m) ^ n = 1)

def weight (_ : (t : ZMod m) ^ n = 1) (j : ZMod n) : ZMod m := (t : ZMod m) ^ j.val

theorem weight_nat (j : ℕ) : weight h (j : ZMod n) = (t : ZMod m) ^ j := by
  unfold weight
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div j n,pow_add,pow_mul,h,one_pow,mul_one]

theorem weight_add [NeZero n] (i j : ZMod n) : weight h (i+j) = weight h i * weight h j := by
  have e : ((i.val + j.val : ℕ) : ZMod n) = i+j := by simp
  rw [← e,weight_nat,pow_add]
  rfl

instance : Mul (Pair h) :=
  ⟨fun u v => ⟨u.x + weight h u.y * v.x, u.y + v.y⟩⟩

instance : One (Pair h) := ⟨⟨0,0⟩⟩
instance : Inv (Pair h) := ⟨fun u => ⟨-(weight h (-u.y) * u.x), -u.y⟩⟩

theorem mul_def (u v : Pair h) :
    u * v = ⟨u.x + weight h u.y * v.x, u.y + v.y⟩ := rfl
theorem one_def : (1 : Pair h) = ⟨0,0⟩ := rfl
theorem inv_def (u : Pair h) : u⁻¹ = ⟨-(weight h (-u.y) * u.x), -u.y⟩ := rfl

variable [NeZero n]

instance : Group (Pair h) where
  mul_assoc u v w := by
    simp only [mul_def,Pair.mk.injEq,weight_add]
    exact ⟨by ring,add_assoc _ _ _⟩
  mul_one u := by simp [mul_def,one_def]
  one_mul u := by simp [mul_def,one_def,weight]
  inv_mul_cancel u := by simp [mul_def,one_def,inv_def]

def a : Pair h := ⟨1,0⟩
def b : Pair h := ⟨0,1⟩

theorem a_pow (i : ℕ) : a h ^ i = ⟨i,0⟩ := by
  induction i with
  | zero => simp [one_def]
  | succ i ih => rw [pow_succ,ih]; simp [a,mul_def,weight]

theorem b_pow (j : ℕ) : b h ^ j = ⟨0,j⟩ := by
  induction j with
  | zero => simp [one_def]
  | succ j ih => rw [pow_succ,ih]; simp [b,mul_def]

theorem a_zpow (i : ℤ) : a h ^ i = ⟨i,0⟩ := by
  cases i with
  | ofNat i => simpa using a_pow h i
  | negSucc i => rw [zpow_negSucc,a_pow]; simp [inv_def,weight]

theorem normal (i j : ℕ) : a h ^ i * b h ^ j = ⟨i,j⟩ := by
  rw [a_pow,b_pow]
  simp [mul_def]

theorem conjugate : b h * a h * (b h)⁻¹ = a h ^ t := by
  have e : weight h 1 = t := by simpa using weight_nat h 1
  rw [a_zpow]
  simp [a,b,mul_def,inv_def,e]

theorem distinct [NeZero m] : Function.Bijective
    (fun z : Fin m × Fin n => a h ^ z.1.val * b h ^ z.2.val) := by
  constructor
  · intro u v e
    simp only [normal,Pair.mk.injEq] at e
    apply Prod.ext
    · apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt u.1.isLt, ZMod.val_natCast_of_lt v.1.isLt]
        using congrArg ZMod.val e.1
    · apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt u.2.isLt, ZMod.val_natCast_of_lt v.2.isLt]
        using congrArg ZMod.val e.2
  · intro u
    exact ⟨(⟨u.x.val,u.x.val_lt⟩,⟨u.y.val,u.y.val_lt⟩), by simp [normal]⟩

end Model

theorem construction (m n : ℕ) [NeZero m] [NeZero n] (t : ℤ) (h : (t : ZMod m)^n = 1) :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ m = 1 ∧ b ^ n = 1 ∧
      b * a * b⁻¹ = a ^ t ∧ Function.Bijective (fun z : Fin m × Fin n => a ^ z.1.val * b ^ z.2.val) := by
  exact ⟨Pair h,inferInstance,a h,b h,by simp [a_pow,one_def],by simp [b_pow,one_def],
    conjugate h,distinct h⟩

end Arche.Lessons.Astra.FreeWordsAndRelations1.Direct
