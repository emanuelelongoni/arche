import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Threes
noncomputable section

variable {G : Type*} [Group G] [Finite G]

def threes (H : Type*) [Group H] := ∀ x : H, x ≠ 1 → orderOf x = 3

abbrev vectors (n : ℕ) := Multiplicative (Fin n → ZMod 3)

theorem all_of_order_three :
    (∀ n : ℕ, Nat.card (vectors n) = 3^n ∧ threes (vectors n)) ∧
    Nat.card (vectors 2) = 9 ∧ Nat.card (vectors 3) = 27 ∧
    (threes G → (∃ n : ℕ, Nat.card G = 3^n) ∧ Nat.card G ≠ 12 ∧ Nat.card G ≠ 21) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have count (n : ℕ) : Nat.card (vectors n) = 3^n := by
    change Nat.card (Fin n → ZMod 3) = _
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  refine ⟨fun n => ⟨count n,?_⟩,count 2,count 3,fun h => ?_⟩
  · intro x hx
    apply orderOf_eq_prime _ hx
    change (3:ℕ) • (x.toAdd : Fin n → ZMod 3) = 0
    funext i
    simp [Pi.smul_apply,nsmul_eq_mul,show (3:ZMod 3) = 0 by decide]
  · have pg : IsPGroup 3 G := by
      intro x
      refine ⟨1,?_⟩
      by_cases e : x = 1
      · simp [e]
      · rw [pow_one,← h x e,pow_orderOf_eq_one]
    have only (p : ℕ) (hp : p.Prime) (d : p ∣ Nat.card G) : p = 3 := by
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p d
      exact hx.symm.trans (h x (orderOf_eq_prime_iff.mp hx).2)
    refine ⟨pg.exists_card_eq,fun e => ?_,fun e => ?_⟩
    · exact (by decide : 2 ≠ 3) (only 2 (by decide) (by rw [e]; decide))
    · exact (by decide : 7 ≠ 3) (only 7 (by decide) (by rw [e]; decide))

theorem cubes :
    (3 ∣ Nat.card G → ∃ x : G, x ≠ 1 ∧ x^3 = (1:G)^3) ∧
    (Function.Injective (fun x : G => x^3) → Nat.card G ≠ 12) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have collision (d : 3 ∣ Nat.card G) : ∃ x : G, x ≠ 1 ∧ x^3 = (1:G)^3 := by
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 3 d
    obtain ⟨a,b⟩ := orderOf_eq_prime_iff.mp hx
    exact ⟨x,b,by rw [a,one_pow]⟩
  refine ⟨collision,fun h e => ?_⟩
  obtain ⟨x,hx,a⟩ := collision (by rw [e]; decide)
  exact hx (h a)

end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Threes
