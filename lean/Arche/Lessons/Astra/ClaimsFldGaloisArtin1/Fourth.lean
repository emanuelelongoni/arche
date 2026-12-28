import Mathlib
namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Fourth
open MeasureTheory Set Real Filter Topology
noncomputable section

open Module
theorem certificate (L : Type*) [Field L] [Fintype L] (h : Fintype.card L = 64) :
    ∃ σ : L ≃+* L, (∀ x, σ x = x^4) ∧
      Nat.card (Subgroup.zpowers σ) = 3 ∧
      Nat.card (FixedPoints.subfield (Subgroup.zpowers σ) L) = 4 := by
  classical
  have hc : ringChar L = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [h])
  have : CharP L 2 := hc ▸ ringChar.charP L
  let σ := (frobeniusEquiv L 2).trans (frobeniusEquiv L 2)
  have apply (x : L) : σ x = x^4 := by
    change (x^2)^2 = x^4
    rw [← pow_mul]
  have ht : σ^3 = 1 := by
    ext x
    change σ (σ (σ x)) = x
    rw [apply,apply,apply,← pow_mul,← pow_mul, show 4*4*4 = Fintype.card L by rw [h]]
    exact FiniteField.pow_card x
  have hn : σ ≠ 1 := by
    intro he
    have hh : ∀ u : Lˣ, u^3=1 := by
      intro u
      apply Units.ext
      change (u:L)^3 = 1
      apply mul_right_cancel₀ u.ne_zero
      rw [← pow_succ, one_mul, ← apply, he]
      rfl
    have div := (FiniteField.forall_pow_eq_one_iff L 3).mp hh
    rw [h] at div
    norm_num at div
  have hg : Nat.card (Subgroup.zpowers σ) = 3 := (Nat.card_zpowers σ).trans (orderOf_eq_prime ht hn)
  refine ⟨σ,apply,hg,?_⟩
  let G := Subgroup.zpowers σ
  let K := FixedPoints.subfield G L
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [show Nat.card G = 3 from hg];decide)
  let : Fintype G := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  have e : finrank K L = 3 := (FixedPoints.finrank_eq_card G L).trans (Nat.card_eq_fintype_card.symm.trans hg)
  have f : Fintype.card L = Fintype.card K ^ finrank K L := Module.card_eq_pow_finrank
  rw [h,e] at f
  change Nat.card K = 4
  rw [Nat.card_eq_fintype_card]
  exact Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0) (f.symm.trans (by decide))

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Fourth
