import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Compatible
noncomputable section
universe u
variable {A : Type u} [AddCommGroup A]

def send {n : ℕ} {a : A} (h : n • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun z : ℤ => z • a) (by simp [add_smul]), by simpa⟩

lemma send_nat {n : ℕ} {a : A} (h : n • a = 0) (j : ℕ) :
    send h (j : ZMod n) = j • a := by
  have he : send h ((j : ℤ) : ZMod n) = (j : ℤ) • a := by simp [send]
  simpa using he

lemma send_val {n : ℕ} [NeZero n] {a : A} (h : n • a = 0) (j : ZMod n) :
    send h j = j.val • a := by simpa using send_nat h j.val

lemma agree {m n : ℕ} [NeZero n] {a : A} (h : n • a = 0)
    {x : ZMod m} {y : ZMod n} (hr : (x.val : ZMod n) = y) :
    x.val • a = y.val • a := by rw [← send_nat h, hr, send_val]

lemma kill {a : A} {m n : ℕ} (h : n • a = 0) (d : n ∣ m) : m • a = 0 := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_comm, mul_smul, h, smul_zero]

#check ULift.addEquiv
#check AddEquiv.ulift
#check Nat.card_ulift
#check card_nsmul_eq_zero
#check ZMod.natCast_zmod_val
#check Nat.card_zmod
#check Rat.num_div_den
#check PNat.ne_zero
#check PNat.coe_mul
#check ZMod.val_natCast
