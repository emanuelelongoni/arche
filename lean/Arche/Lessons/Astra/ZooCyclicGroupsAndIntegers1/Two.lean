import Mathlib

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Two

variable {G H : Type*} [Group G] [Group H]

private lemma cases₂ (h : Nat.card G = 2) (a : G) (ha : a ≠ 1) (x : G) :
    x = 1 ∨ x = a :=
  or_iff_not_imp_left.mpr fun hx => ((Nat.card_eq_two_iff' 1).mp h).unique hx ha

private lemma cancel (h : Nat.card G = 2) (a : G) (ha : a ≠ 1) : a * a = 1 := by
  refine (cases₂ h a ha (a * a)).resolve_right fun he => ha ?_
  exact mul_left_cancel (he.trans (mul_one a).symm)

private lemma lagrange (h : Nat.card G = 2) (a : G) (ha : a ≠ 1) : a * a = 1 := by
  have hd := orderOf_dvd_natCard a
  rw [h] at hd
  have ho := (Nat.dvd_prime Nat.prime_two |>.mp hd).resolve_left (mt orderOf_eq_one_iff.mp ha)
  rw [← pow_two, ← ho, pow_orderOf_eq_one]

def Table (a : G) : Prop :=
  a ^ 2 = 1 ∧ a ^ 2 ≠ a ∧ (1 : G) * 1 = 1 ∧ 1 * a = a ∧ a * 1 = a ∧ a * a = 1 ∧
    Nonempty (G ≃* Multiplicative (ZMod 2))

private lemma matching (hg : Nat.card G = 2) (hh : Nat.card H = 2)
    (a : G) (b : H) (ha : a ≠ 1) (hb : b ≠ 1) (sa : a * a = 1) (sb : b * b = 1) :
    ∃ e : G ≃* H, e 1 = 1 ∧ e a = b := by
  classical
  let f : G ≃ H :=
    { toFun := fun x => if x = 1 then 1 else b
      invFun := fun y => if y = 1 then 1 else a
      left_inv := by
        intro x
        rcases cases₂ hg a ha x with rfl | rfl <;> simp [ha, hb]
      right_inv := by
        intro y
        rcases cases₂ hh b hb y with rfl | rfl <;> simp [ha, hb] }
  have f1 : f 1 = 1 := ite_eq_left rfl
  have fa : f a = b := ite_eq_right ha
  have fm : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    rcases cases₂ hg a ha x with hx | hx <;>
      rcases cases₂ hg a ha y with hy | hy <;> simp [hx, hy, f1, fa, sa, sb]
  exact ⟨{ f with map_mul' := fm }, f1, fa⟩

private lemma table (h : Nat.card G = 2) (a : G) (ha : a ≠ 1) (sa : a * a = 1)
    (sz : ∀ b : Multiplicative (ZMod 2), b ≠ 1 → b * b = 1) : Table a := by
  have hz : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_zmod]
  obtain ⟨b,hb,_⟩ := (Nat.card_eq_two_iff' 1).mp hz
  obtain ⟨e,_⟩ := matching h hz a b ha hb sa (sz b hb)
  exact ⟨by rw [pow_two,sa], by rw [pow_two,sa]; exact ha.symm, one_mul _, one_mul _,
    mul_one _, sa, ⟨e⟩⟩

theorem by_cancel (hg : Nat.card G = 2) (a : G) (ha : a ≠ 1) :
    Table a ∧ ∀ (H : Type*) [Group H], Nat.card H = 2 → ∀ b : H, b ≠ 1 →
      ∃ e : G ≃* H, e 1 = 1 ∧ e a = b := by
  have hz : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  exact ⟨table hg a ha (cancel hg a ha) (cancel hz),
    fun _ _ hh b hb => matching hg hh a b ha hb (cancel hg a ha) (cancel hh b hb)⟩

theorem by_lagrange (hg : Nat.card G = 2) (a : G) (ha : a ≠ 1) :
    Table a ∧ ∀ (H : Type*) [Group H], Nat.card H = 2 → ∀ b : H, b ≠ 1 →
      ∃ e : G ≃* H, e 1 = 1 ∧ e a = b := by
  have hz : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  exact ⟨table hg a ha (lagrange hg a ha) (lagrange hz),
    fun _ _ hh b hb => matching hg hh a b ha hb (lagrange hg a ha) (lagrange hh b hb)⟩

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Two
