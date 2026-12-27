import Arche.Lessons.Astra.PgroupsElementaryAbelian1.Product
namespace Arche.Lessons.Astra.PgroupsElementaryAbelian1.Power
/-- In an abelian group this is the exponent-dividing-p criterion. -/
def Elementary (p : ℕ) (G : Type*) [CommGroup G] := ∀ x : G, x^p = 1

theorem properties (p : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    let f := powMonoidHom (α := A) p
    f.ker.Characteristic ∧ f.range.Characteristic ∧
    Elementary p f.ker ∧ Elementary p (A ⧸ f.range) ∧
    Nat.card f.ker = Nat.card (A ⧸ f.range) ∧
    Nat.card f.ker * Nat.card f.range = Nat.card A ∧
    (Elementary p A ↔ f.ker = ⊤) ∧ (f.ker = ⊤ ↔ f.range = ⊥) := by
  intro f
  have prod : Nat.card f.ker * Nat.card f.range = Nat.card A := by
    have h := f.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm] at h
    exact h.symm
  have top : f.ker = ⊤ ↔ Elementary p A := by
    rw [eq_top_iff]
    exact ⟨fun h x => h (Subgroup.mem_top x), fun h x _ => h x⟩
  refine ⟨Subgroup.characteristic_iff_map_le.mpr ?_, Subgroup.characteristic_iff_map_le.mpr ?_,
    ?_, ?_, ?_, prod, top.symm, ?_⟩
  · rintro e _ ⟨x,hx,rfl⟩
    change x ^ p = 1 at hx
    change e x ^ p = 1
    rw [← map_pow,hx,map_one]
  · rintro e _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x,(map_pow e x p).symm⟩
  · intro x
    exact Subtype.ext (show x.val ^ p = 1 from x.property)
  · intro x
    refine QuotientGroup.induction_on x fun a => ?_
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  · exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (prod.trans f.range.card_eq_card_quotient_mul_card_subgroup)
  · rw [top,eq_bot_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩
      exact h x
    · intro h x
      exact h (show f x ∈ f.range from ⟨x,rfl⟩)
theorem certificate (p : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [Finite A]
    (_h : IsPGroup p A) :
    let f := powMonoidHom (α := A) p
    (∀ x, x ∈ f.ker ↔ x^p = 1) ∧ (∀ y, y ∈ f.range ↔ ∃ x : A, x^p = y) ∧
    (∀ d : ℕ, ∀ a : Fin d → ℕ, (∀ i, 1 ≤ a i) →
      (A ≃* (∀ i, Multiplicative (ZMod (p ^ a i)))) → Nat.card f.ker = p^d) ∧
    f.ker.Characteristic ∧ f.range.Characteristic ∧
    Elementary p f.ker ∧ Elementary p (A ⧸ f.range) ∧
    Nat.card f.ker = Nat.card (A ⧸ f.range) ∧
    Nat.card f.ker * Nat.card f.range = Nat.card A ∧
    (Elementary p A ↔ f.ker = ⊤) ∧ (f.ker = ⊤ ↔ f.range = ⊥) :=
  ⟨fun _ => Iff.rfl, fun _ => MonoidHom.mem_range,
    fun _ a ha e => Product.count a ha e, properties p A⟩

example : Elementary 2 (Multiplicative (ZMod 2)) := by unfold Elementary; decide
example : ¬ Elementary 2 (Multiplicative (ZMod 4)) := by unfold Elementary; decide
end Arche.Lessons.Astra.PgroupsElementaryAbelian1.Power
