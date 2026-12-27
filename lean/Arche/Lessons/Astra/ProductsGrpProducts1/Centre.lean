import Mathlib

namespace Arche.Lessons.Astra.ProductsGrpProducts1.Centre
open Subgroup

/-- The powers of each generator commute with the generator itself.
Cancel these powers when testing the two generators. -/
lemma tests {G : Type*} [Group G] (a b : G) (i : ℤ) (j : ℕ)
    (form : ∀ g : G, ∃ k l : ℤ, g = a ^ k * b ^ l) :
    a ^ i * b ^ j ∈ center G ↔ Commute b (a ^ i) ∧ Commute (b ^ j) a := by
  have ca := ((Commute.refl a).zpow_right i).eq
  have cb := ((Commute.refl b).pow_right j).eq
  rw [mem_center_iff]
  constructor
  · intro h
    have ha := h a
    have hb := h b
    rw [← mul_assoc,ca,mul_assoc,mul_assoc,mul_left_cancel_iff] at ha
    rw [mul_assoc (a ^ i) (b ^ j),← cb,← mul_assoc,← mul_assoc,mul_right_cancel_iff] at hb
    exact ⟨hb,ha.symm⟩
  · rintro ⟨hb,ha⟩ g
    obtain ⟨k,l,rfl⟩ := form g
    exact (((Commute.refl a).zpow_right i).mul_right ha.symm |>.zpow_left k).mul_left
      ((hb.mul_right ((Commute.refl b).pow_right j)).zpow_left l)

theorem centre {G : Type*} [Group G] (a b : G) (n d : ℕ) (t : ℤ) (ha : orderOf a = n)
    (form : ∀ x : G, ∃ i j : ℤ, x = a ^ i * b ^ j)
    (mul : ∀ (i : ℤ) (j : ℕ) (k l : ℤ), a ^ i * b ^ j * (a ^ k * b ^ l) =
      a ^ (i + t^j*k) * b ^ ((j:ℤ)+l))
    (hd : IsLeast {r : ℕ | 0 < r ∧ (t : ZMod n)^r = 1} d) :
    ∀ (i : ℤ) (j : ℕ), a^i * b^j ∈ Subgroup.center G ↔ (n : ℤ) ∣ i*(t-1) ∧ d ∣ j := by
  intro i j
  have od : d = orderOf (t : ZMod n) := by
    have fin : IsOfFinOrder (t : ZMod n) := isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd.1⟩
    exact le_antisymm (hd.2 ⟨fin.orderOf_pos,pow_orderOf_eq_one _⟩)
      (orderOf_le_of_pow_eq_one hd.1.1 hd.1.2)
  have act (k : ℤ) (r : ℕ) : b^r * a^k = a^(t^r*k) * b^r := by simpa using mul 0 r k 0
  rw [tests a b i j form, od, orderOf_dvd_iff_pow_eq_one]
  apply and_congr
  · have h : b * a^i = a^(t*i) * b := by simpa using act i 1
    rw [commute_iff_eq,h,mul_right_cancel_iff,eq_comm,zpow_eq_zpow_iff_modEq,
      ha,Int.modEq_iff_dvd,show t*i-i = i*(t-1) by ring]
  · have h : b^j * a = a^(t^j) * b^j := by simpa using act 1 j
    rw [commute_iff_eq,h,mul_right_cancel_iff]
    change a^(t^j) = a ↔ _
    conv_lhs => rhs; rw [← zpow_one a]
    rw [zpow_eq_zpow_iff_modEq,ha,← ZMod.intCast_eq_intCast_iff, Int.cast_pow,Int.cast_one]

end Arche.Lessons.Astra.ProductsGrpProducts1.Centre
