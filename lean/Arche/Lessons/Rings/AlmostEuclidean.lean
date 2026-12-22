import Arche.Lessons.Rings.Euclid

namespace Arche.Almost
open Arche.Lessons.Rings.Euclid UniqueFactorizationMonoid
variable {A : Type*} [CommRing A] [IsDomain A]

structure Pair (d : A → ℕ) : Prop where
  zero : ∀ a, d a = 0 ↔ a = 0
  mono : ∀ a b, b ≠ 0 → d a ≤ d (a*b)
  reduce : ∀ a b, a ≠ 0 → ¬ a ∣ b → ∃ x y, 0 < d (a*x + b*y) ∧ d (a*x + b*y) < d a

omit [IsDomain A] in
theorem principal {d : A → ℕ} (p : Pair d) : IsPrincipalIdealRing A := by
  constructor
  intro I
  by_cases h : I = ⊥
  · exact ⟨0, by simp [h]⟩
  obtain ⟨a,ha,lo⟩ := least (fun z : Nonzero A => d z.val) h
  refine ⟨a.val, (inclusions ha ?_).2⟩
  intro b hb
  by_cases e : a.val ∣ b
  · obtain ⟨x,hx⟩ := e
    exact ⟨x, hx.trans (mul_comm _ _)⟩
  obtain ⟨x,y,hpos,hlt⟩ := p.reduce _ _ a.property e
  have hn : a.val*x+b*y ≠ 0 := fun hz => hpos.ne' ((p.zero _).mpr hz)
  have hm := I.add_mem (I.mul_mem_right x ha) (I.mul_mem_right y hb)
  exact False.elim (hlt.not_ge (lo ⟨_,hn⟩ hm))

theorem characterization : IsPrincipalIdealRing A ↔ ∃ d : A → ℕ, Pair d := by
  classical
  refine ⟨fun h => ?_, fun ⟨_,p⟩ => principal p⟩
  let d : A → ℕ := fun a => if a = 0 then 0 else 2 ^ (factors a).card
  have formula {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
      d (a*b) = 2 ^ ((factors a).card + (factors b).card) := by
    simp only [d, ite_eq_right (mul_ne_zero ha hb), Multiset.card_eq_card_of_rel (factors_mul ha hb),
      Multiset.card_add]
  have z : ∀ a, d a = 0 ↔ a = 0 := by
    intro a
    by_cases ha : a = 0 <;> simp [d, ha]
  refine ⟨d,z,?_,?_⟩
  · intro a b hb
    by_cases ha : a = 0
    · simp [ha]
    rw [formula ha hb, show d a = _ from ite_eq_right ha]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  intro a b ha hab
  let I : Ideal A := Ideal.span {a,b}
  obtain ⟨⟨c,hc⟩⟩ := h.principal I
  change I = Ideal.span {c} at hc
  have ca : c ∣ a := Ideal.mem_span_singleton.mp (hc ▸ (show a ∈ I from
    Ideal.subset_span (by simp)))
  have cb : c ∣ b := Ideal.mem_span_singleton.mp (hc ▸ (show b ∈ I from
    Ideal.subset_span (by simp)))
  have cm : c ∈ I := by rw [hc]; exact Ideal.subset_span (by simp)
  obtain ⟨x,y,hxy⟩ := Ideal.mem_span_pair.mp cm
  obtain ⟨u,hu⟩ := ca
  have cn : c ≠ 0 := fun e => ha (by rw [hu,e,zero_mul])
  have un : u ≠ 0 := fun e => ha (by rw [hu,e,mul_zero])
  have nu : ¬ IsUnit u := by
    intro hunit
    apply hab
    obtain ⟨v,hv⟩ := isUnit_iff_dvd_one.mp hunit
    exact dvd_trans (show a ∣ c from ⟨v, by rw [hu,mul_assoc,← hv,mul_one]⟩) cb
  have up : 0 < (factors u).card :=
    Multiset.card_pos.mpr (fun e => nu ((factors_eq_zero un).mp e))
  refine ⟨x,y,?_⟩
  rw [mul_comm a x, mul_comm b y,hxy]
  refine ⟨Nat.pos_of_ne_zero (fun e => cn ((z c).mp e)),?_⟩
  rw [hu, formula cn un, show d c = _ from ite_eq_right cn]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_add_of_pos_right up)

end Arche.Almost
