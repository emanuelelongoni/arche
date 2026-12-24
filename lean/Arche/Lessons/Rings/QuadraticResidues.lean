import Mathlib

namespace Arche.QuadraticResidues
variable {R : Type*} [CommRing R]

def equation (a b c x : R) := a*x^2+b*x+c = 0

theorem square (a b c x : R) :
    (2*a*x+b)^2 - (b^2-4*a*c) = 4*a*(a*x^2+b*x+c) := by ring

theorem formula (a b c : R) (two : IsUnit (2 : R)) (u : IsUnit a) :
    IsUnit (2*a) ∧ (∀ x, equation a b c x ↔ (2*a*x+b)^2 = b^2-4*a*c) ∧
    ∀ t : R, t*(2*a) = 1 →
      (∀ s : R, s^2 = b^2-4*a*c → equation a b c (t*(s-b))) ∧
      (∀ x : R, t*((2*a*x+b)-b) = x) ∧ (∀ s : R, 2*a*(t*(s-b))+b = s) := by
  have inv := two.mul u
  have four : IsUnit (4*a) := by rw [show (4:R) = 2*2 by ring]; exact (two.mul two).mul u
  have iff' (x : R) : equation a b c x ↔ (2*a*x+b)^2 = b^2-4*a*c := by
    rw [← sub_eq_zero,square]
    exact ⟨fun h => by rw [show a*x^2+b*x+c = 0 from h,mul_zero],
      fun h => four.mul_left_cancel (by rw [h,mul_zero])⟩
  refine ⟨inv,iff',fun t ht => ?_⟩
  have right (s : R) : 2*a*(t*(s-b))+b=s := by
    rw [← mul_assoc,mul_comm (2*a) t,ht,one_mul,sub_add_cancel]
  exact ⟨fun s h => (iff' _).mpr (by rw [right,h]),fun x => by
    rw [add_sub_cancel_right,← mul_assoc,ht,one_mul],right⟩

theorem denominator (a b c : R) :
    (IsUnit (2*a) ↔ IsUnit (2:R) ∧ IsUnit a) ∧
    (IsUnit (2*a) → (∀ x, equation a b c x ↔ (2*a*x+b)^2 = b^2-4*a*c) ∧
      ∀ t : R, t*(2*a) = 1 →
        (∀ s : R, s^2 = b^2-4*a*c → equation a b c (t*(s-b))) ∧
        (∀ x : R, t*((2*a*x+b)-b) = x) ∧ (∀ s : R, 2*a*(t*(s-b))+b = s)) := by
  have split : IsUnit (2*a) → IsUnit (2:R) ∧ IsUnit a := by
    intro h
    obtain ⟨t,e⟩ := isUnit_iff_dvd_one.mp h
    exact ⟨IsUnit.of_mul_eq_one (a*t) (by rw [← mul_assoc,← e]),
      IsUnit.of_mul_eq_one (2*t) (by rw [← mul_assoc,mul_comm a,← e])⟩
  exact ⟨⟨split,fun h => h.1.mul h.2⟩,fun h => (formula a b c (split h).1 (split h).2).2⟩

abbrev A := ZMod 15

theorem first :
    ((2:A)*8 = 1) ∧ (∀ s : A, s^2 = 1 ↔ s=1 ∨ s=4 ∨ s=11 ∨ s=14) ∧
    (∀ x : A, x^2+x = 0 ↔ x=0 ∨ x=5 ∨ x=9 ∨ x=14) := by
  have two : IsUnit (2:A) := IsUnit.of_mul_eq_one 8 (by decide)
  obtain ⟨_,corr,inv⟩ := formula (1:A) 1 0 two isUnit_one
  have roots : ∀ s : A, s^2 = 1 ↔ s=1 ∨ s=4 ∨ s=11 ∨ s=14 := by
    have table : ∀ t : A, t.val ≤ 7 → (t^2 = 1 ↔ t=1 ∨ t=4) := by decide
    have half : ∀ t : A, t.val ≤ 7 ∨ (-t).val ≤ 7 := by decide
    intro s
    constructor
    · intro h
      rcases half s with pos|neg
      · exact (table s pos).mp h |>.imp_right Or.inl
      have hneg : (-s)^2 = 1 := by rw [neg_sq,h]
      rcases (table (-s) neg).mp hneg with e|e
      · have : s = -(1:A) := by rw [← e, neg_neg]
        rw [this]
        decide
      · have : s = -(4:A) := by rw [← e, neg_neg]
        rw [this]
        decide
    · rintro (rfl|rfl|rfl|rfl) <;> decide
  have solve : ∀ s : A, s^2 = 1 → 8*(s-1)=0 ∨ 8*(s-1)=5 ∨ 8*(s-1)=9 ∨ 8*(s-1)=14 := by
    intro s h
    rcases (roots s).mp h with rfl|rfl|rfl|rfl <;> decide
  refine ⟨by decide, roots,fun x => ⟨fun h => ?_,?_⟩⟩
  · have hs := (corr x).mp (by simpa [equation] using h)
    have hx := (inv 8 (by decide)).2.1 x
    rw [← hx]
    exact solve _ (by simpa using hs)
  · rintro (rfl|rfl|rfl|rfl) <;> decide

def mod3 : A →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 15) _
def mod5 : A →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 15) _

theorem second :
    (¬ IsUnit (3:A)) ∧ (¬ IsUnit (6:A)) ∧ ((1:A)^2-4*3*1=4) ∧
    (∀ s : A, s^2=4 ↔ s=2 ∨ s=7 ∨ s=8 ∨ s=13) ∧
    (∀ x : A, 3*x^2+x+1=0 ↔ x=2 ∨ x=11) := by
  have notUnit : ∀ a : A, a*5=0 → ¬ IsUnit a := by
    intro a h u
    exact (by decide : (5:A) ≠ 0) (u.mul_left_cancel (by rw [h,mul_zero]))
  have three : ∀ x : ZMod 3, 3*x^2+x+1=0 ↔ x=2 := by decide
  have five : ∀ x : ZMod 5, 3*x^2+x+1=0 ↔ x=1 ∨ x=2 := by decide
  have lifts : ∀ x : A, mod3 x=2 → (mod5 x=1 ∨ mod5 x=2) → x=2 ∨ x=11 := by decide
  refine ⟨notUnit _ (by decide),notUnit _ (by decide),by decide,by decide,fun x => ⟨fun h => ?_,?_⟩⟩
  · have e := congrArg mod3 h
    have d := congrArg mod5 h
    exact lifts x ((three _).mp (by simpa [show mod3 3 = 3 by decide] using e)) ((five _).mp (by simpa [show mod5 3 = 3 by decide] using d))
  · rintro (rfl|rfl) <;> decide

theorem printed : (2:A)^2 = 4 ∧ 3*(2:A)^2+2+1=0 := by decide

end Arche.QuadraticResidues
