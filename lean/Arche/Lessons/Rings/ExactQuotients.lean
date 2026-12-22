import Mathlib

namespace Arche.ExactQuotients

section
variable {R : Type*} [CommRing R]

theorem zero (a : R) : a ∣ 0 ∧ ((0 : R) ∣ a ↔ a = 0) := by
  refine ⟨⟨0, (mul_zero a).symm⟩, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact hx.trans (zero_mul x)
  · rintro rfl
    exact ⟨0, (zero_mul 0).symm⟩

theorem preorder (a b c : R) : a ∣ a ∧ (a ∣ b → b ∣ c → a ∣ c) := by
  refine ⟨⟨1, (mul_one a).symm⟩, ?_⟩
  rintro ⟨x, rfl⟩ ⟨y, rfl⟩
  exact ⟨x*y, mul_assoc a x y⟩

theorem units (r : R) :
    (IsUnit r ↔ ∀ s, r ∣ s) ∧ ((∀ s, r ∣ s) ↔ {s | ∃ x, s = r*x} = Set.univ) ∧
    ({s | ∃ x, s = r*x} : Set R) = {s | ∃ x, s = x*r} := by
  constructor
  · constructor
    · rintro ⟨u, rfl⟩ s
      exact ⟨↑u⁻¹ * s, by rw [← mul_assoc, u.mul_inv, one_mul]⟩
    · intro h
      obtain ⟨x,hx⟩ := h 1
      exact ⟨⟨r,x,hx.symm,(mul_comm x r).trans hx.symm⟩, rfl⟩
  · refine ⟨⟨fun h => Set.eq_univ_of_forall h, ?_⟩, ?_⟩
    · intro h s
      show s ∈ {s | ∃ x, s = r*x}
      rw [h]
      exact Set.mem_univ _
    · ext s
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨x,hx.trans (mul_comm _ _)⟩
      · rintro ⟨x,hx⟩
        exact ⟨x,hx.trans (mul_comm _ _)⟩

end

theorem field {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    (b*a⁻¹)*a = b ∧ a ∣ b := by
  have h : (b*a⁻¹)*a = b := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  exact ⟨h, b*a⁻¹, h.symm.trans (mul_comm _ _)⟩

theorem fourteen : (2 : ZMod 14) ≠ 0 ∧ (4 : ZMod 14) ≠ 11 ∧
    (∀ x : ZMod 14, 2*x = 8 ↔ x = 4 ∨ x = 11) := by decide

variable {D : Type*} [CommRing D] [IsDomain D] {a b c d p q r x : D}

theorem unique (hb : b ≠ 0) (hd : b ∣ a) : ∃! q, b*q = a := by
  obtain ⟨q,hq⟩ := hd
  refine ⟨q,hq.symm,fun y hy => ?_⟩
  have hz : b*(y-q) = 0 := by rw [mul_sub, hy, hq.symm, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb)

def Exact (a b q : D) : Prop := b ≠ 0 ∧ b*q = a

theorem Exact.uniqueValue (h : Exact a b p) (k : Exact a b q) : p = q :=
  (unique h.1 ⟨p,h.2.symm⟩).unique h.2 k.2

theorem unitValue (a : D) (u : Dˣ) : Exact a (u : D) (a * ↑u⁻¹) := by
  refine ⟨u.ne_zero, ?_⟩
  rw [← mul_assoc, mul_comm (u : D) a, mul_assoc, u.mul_inv, mul_one]

theorem cross (h : Exact a b p) (k : Exact c d q) :
    p = q ↔ a*d = b*c := by
  have left : a*d = b*d*p := by rw [← h.2]; ac_rfl
  have right : b*c = b*d*q := by rw [← k.2, mul_assoc]
  rw [left, right]
  refine ⟨fun e => congrArg (b*d*·) e, fun e => ?_⟩
  have hn := mul_ne_zero h.1 k.1
  exact Exact.uniqueValue (a := b*d*q) ⟨hn,e⟩ ⟨hn,rfl⟩

theorem scale (h : Exact a b p) (hx : x ≠ 0) : Exact (a*x) (b*x) p := by
  refine ⟨mul_ne_zero h.1 hx, ?_⟩
  rw [← h.2]; ac_rfl

theorem product (h : Exact a b p) (k : Exact c d q) : Exact (a*c) (b*d) (p*q) := by
  refine ⟨mul_ne_zero h.1 k.1, ?_⟩
  rw [← h.2, ← k.2]; ac_rfl

omit [IsDomain D] in
theorem cofactor (h : Exact (a*b) r p) (hn : a*b ≠ 0) : Exact (a*b) p r := by
  refine ⟨fun hp => hn ?_, (mul_comm _ _).trans h.2⟩
  rw [← h.2, hp, mul_zero]

theorem nested (h : Exact a b p) (k : Exact c d q) (ha : a ≠ 0) (hd : p ∣ q) :
    ∃ x, Exact q p x ∧ Exact (b*c) (a*d) x := by
  have hp : p ≠ 0 := fun e => ha (by rw [← h.2, e, mul_zero])
  obtain ⟨x,hx⟩ := hd
  refine ⟨x, ⟨hp,hx.symm⟩, mul_ne_zero ha k.1, ?_⟩
  rw [← h.2, ← k.2, hx]; ac_rfl

end Arche.ExactQuotients
