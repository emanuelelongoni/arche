import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Examples
set_option autoImplicit false

/-- Existence in the quotient and the conclusions valid for every lift. -/
lemma lifts {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card (G ⧸ N)) :
    (∃ x : G, orderOf (QuotientGroup.mk' N x) = p) ∧
    ∀ x : G, orderOf (QuotientGroup.mk' N x) = p →
      QuotientGroup.mk' N x ^ orderOf x = 1 ∧ p ∣ orderOf x ∧
      ∀ r : ℕ, orderOf x = p*r → orderOf (x^r) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
  refine ⟨⟨x,hy⟩,?_⟩
  intro z hz
  have h : QuotientGroup.mk' N z ^ orderOf z = 1 := by
    rw [← map_pow,pow_orderOf_eq_one,map_one]
  refine ⟨h,hz ▸ orderOf_dvd_of_pow_eq_one h,?_⟩
  intro r hr
  have pos := orderOf_pos z
  rw [hr] at pos
  have hr' : 0 < r := Nat.pos_of_mul_pos_left pos
  have hdiv : r ∣ orderOf z := hr.symm ▸ dvd_mul_left _ _
  rw [orderOf_pow_of_dvd hr'.ne' hdiv,hr,Nat.mul_div_cancel _ hr']

def even4 : AddSubgroup (ZMod 4) := (nsmulAddMonoidHom (α := ZMod 4) 2).ker

lemma even_mem : ∀ x : ZMod 4, x ∈ even4 ↔ x = 0 ∨ x = 2 := by
  change ∀ x : ZMod 4, (2:ℕ) • x = 0 ↔ x = 0 ∨ x = 2
  decide

lemma quotient_size : Nat.card (ZMod 4 ⧸ even4) = 2 := by
  have h : Nat.card even4 = 2 := by
    rw [Nat.card_eq_two_iff' (0 : even4)]
    refine ⟨⟨2,(even_mem _).mpr (Or.inr rfl)⟩,?_,?_⟩
    · exact fun he => (by decide : (2:ZMod 4) ≠ 0) (congrArg Subtype.val he)
    · intro x hx
      exact Subtype.ext (((even_mem _).mp x.property).resolve_left (fun e => hx (Subtype.ext e)))
  have eq := even4.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_zmod,h] at eq
  omega

theorem from_the_quotient :
    (type_of% @lifts) ∧
    (∀ x : ZMod 4, x ∈ even4 ↔ x = 0 ∨ x = 2) ∧
    Nat.card (ZMod 4 ⧸ even4) = 2 ∧
    addOrderOf (QuotientAddGroup.mk' even4 1) = 2 ∧
    addOrderOf (1 : ZMod 4) = 4 := by
  refine ⟨@lifts,even_mem,quotient_size,?_,ZMod.addOrderOf_one 4⟩
  apply addOrderOf_eq_prime
  · rw [← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,even_mem]
    decide
  · rw [Ne,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,even_mem]
    decide

end Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Examples
