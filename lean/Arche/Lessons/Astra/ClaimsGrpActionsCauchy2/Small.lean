import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Small
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {G : Type*} [Group G] [Finite G]

theorem cauchyIff (p : ℕ) (hp : p.Prime) :
    (∃ g : G, orderOf g = p) ↔ p ∣ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun ⟨g,e⟩ => e ▸ orderOf_dvd_natCard g, exists_prime_orderOf_dvd_card' p⟩

theorem residues :
    ∃ a b c : (ZMod 31)ˣ, a.val = 30 ∧ b.val = 5 ∧ c.val = 2 ∧
    orderOf a = 2 ∧ orderOf b = 3 ∧ orderOf c = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨⟨30,30,by decide,by decide⟩,⟨5,25,by decide,by decide⟩,
    ⟨2,16,by decide,by decide⟩,rfl,rfl,rfl,?_,?_,?_⟩ <;>
    apply orderOf_eq_prime <;> decide

theorem ten (hc : Nat.card G = 10) :
    ∃ a b : G, orderOf b = 5 ∧ orderOf a = 2 ∧ (∀ n : ℤ, a ≠ b ^ n) ∧
      Function.Bijective (fun p : Bool × Fin 5 => if p.1 then a * b ^ p.2.val else b ^ p.2.val) := by
  obtain ⟨a,ha⟩ := (cauchyIff (G := G) 2 Nat.prime_two).mpr (by rw [hc]; decide)
  obtain ⟨b,hb⟩ := (cauchyIff (G := G) 5 (by decide)).mpr (by rw [hc]; decide)
  have h : ∀ n : ℤ, a ≠ b ^ n := by
    intro n he
    have v : a ^ 5 = 1 := by
      rw [he, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hb,
        pow_orderOf_eq_one, one_zpow]
    have t := orderOf_dvd_of_pow_eq_one v
    rw [ha] at t
    contradiction
  refine ⟨a,b,hb,ha,h,?_⟩
  have neq (i j : Fin 5) : a * b ^ i.val ≠ b ^ j.val := by
    intro he
    apply h ((j.val:ℤ) - i.val)
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← he, mul_inv_cancel_right]
  have inj (i j : Fin 5) (he : b ^ i.val = b ^ j.val) : i = j :=
    Fin.ext (pow_injOn_Iio_orderOf (show i.val < orderOf b by rw [hb];exact i.isLt)
      (show j.val < orderOf b by rw [hb];exact j.isLt) he)
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hc
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Fintype.card_prod,hc]⟩
  rintro ⟨u,i⟩ ⟨v,j⟩
  cases u <;> cases v <;> simp [neq,Ne.symm (neq j i)] <;> exact inj i j

end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Small
