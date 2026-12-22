import Mathlib
import Arche.Lessons.Rings.ExactQuotients
import Arche.Lessons.Rings.RadicalUnits

namespace Arche.UnitMultiples
open Arche.RadicalUnits
variable {R : Type*} [CommRing R] {a b x : R}

theorem equivalence : Equivalence (related (R := R)) where
  refl a := ⟨1, isUnit_one, (one_mul a).symm⟩
  symm := by
    rintro a b ⟨u, ⟨v,rfl⟩, rfl⟩
    exact ⟨↑v⁻¹, v⁻¹.isUnit, by rw [← mul_assoc, v.inv_mul, one_mul]⟩
  trans := by
    rintro a b c ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨v*u, hv.mul hu, (mul_assoc _ _ _).symm⟩

private theorem regularRight (h : a ∣ b) (k : b ∣ a)
    (hb : b = 0 ∨ ∀ t : R, b*t = 0 → t = 0) : related a b := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  rcases hb with e | e
  · exact ⟨1, isUnit_one, by rw [hv, e, zero_mul, one_mul]⟩
  have H : b * (1-u*v) = 0 := by
    rw [mul_sub,mul_one,mul_comm u,← mul_assoc,← hv,← hu,sub_self]
  exact ⟨u, IsUnit.of_mul_eq_one _ (sub_eq_zero.mp (e _ H)).symm,hu.trans (mul_comm _ _)⟩

theorem regular (h : a ∣ b) (k : b ∣ a)
    (hreg : (b = 0 ∨ ∀ t : R, b*t = 0 → t = 0) ∨
            (a = 0 ∨ ∀ t : R, a*t = 0 → t = 0)) : related a b := by
  rcases hreg with hb | ha
  · exact regularRight h k hb
  · exact equivalence.symm (regularRight k h ha)

def Proper (a b : R) := a ∣ b ∧ ¬ related a b

theorem idealTest (R : Type*) [CommRing R] :
    strong R ↔ ∀ a b : R, Proper a b ↔ Ideal.span {b} < Ideal.span {a} := by
  have incl (a b : R) : Ideal.span {b} ≤ Ideal.span {a} ↔ a ∣ b := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro hs a b
    rw [lt_iff_le_not_ge, incl, incl]
    exact ⟨fun h => ⟨h.1, fun k => h.2 (hs a b h.1 k)⟩,
      fun h => ⟨h.1, fun k => h.2 (mutualDivisors k).2⟩⟩
  · intro ht a b h k
    by_contra hn
    exact ((ht a b).mp ⟨h,hn⟩).not_ge ((incl b a).mpr k)

theorem residue : (8 : ZMod 14) = 11*2 ∧ (8 : ZMod 14) = 4*2 ∧
    IsUnit (11 : ZMod 14) ∧ ¬ IsUnit (4 : ZMod 14) := by
  refine ⟨by decide, by decide, IsUnit.of_mul_eq_one 9 (by decide), ?_⟩
  intro h
  exact (by decide : (7 : ZMod 14) ≠ 0) (h.mul_right_cancel
    (show (4 : ZMod 14)*7 = 4*0 by decide))

theorem exercise : IsUnit (3 : ZMod 14) ∧ Proper (3 : ZMod 14) 6 := by
  have hu : IsUnit (3 : ZMod 14) := IsUnit.of_mul_eq_one 5 (by decide)
  refine ⟨hu, ⟨2, by decide⟩, ?_⟩
  rintro ⟨u,h,e⟩
  have table : ∀ t : ZMod 14, (∃ v, t*v = 1) →
      (t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 9 ∨ t = 11 ∨ t = 13) ∧ t*3 ≠ 6 := by decide
  exact (table u h.exists_right_inv).2 e.symm

variable [IsDomain R]

theorem multiplier (ha : a ≠ 0) (h : related a b) (hx : b = x*a) :
    IsUnit x ∧ ∀ y, b = y*a → y = x := by
  obtain ⟨u,hu,e⟩ := h
  have compare (y : R) (hy : b = y*a) : y = x := by
    have hz : (y-x)*a = 0 := by rw [sub_mul, ← hy, ← hx, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ha)
  exact ⟨compare u e ▸ hu, compare⟩

theorem zeroPair (R : Type*) [CommRing R] [IsDomain R] :
    related (0:R) 0 ∧ (∀ t : R, 0 = t*0) ∧ ¬ IsUnit (0:R) ∧ (0:R) ≠ 1 :=
  ⟨equivalence.refl _, fun t => (mul_zero t).symm, not_isUnit_zero, zero_ne_one⟩

theorem criterion (hb : b ≠ 0) (hx : b = a*x) :
    a ≠ 0 ∧ x ≠ 0 ∧ (∀ y, b = a*y → y = x) ∧ (Proper a b ↔ ¬ IsUnit x) := by
  have h := mul_ne_zero_iff.mp (hx ▸ hb : a*x ≠ 0)
  have uniq : ∀ y, b = a*y → y = x := fun _ hy =>
    (Arche.ExactQuotients.unique h.1 ⟨x,hx⟩).unique hy.symm hx.symm
  rw [mul_comm] at hx
  exact ⟨h.1,h.2,uniq, fun hp hu => hp.2 ⟨x,hu,hx⟩,
    fun hn => ⟨⟨x,hx.trans (mul_comm _ _)⟩, fun hrel => hn (multiplier h.1 hrel hx).1⟩⟩

end Arche.UnitMultiples
