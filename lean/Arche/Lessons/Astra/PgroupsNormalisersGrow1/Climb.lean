import Arche.Lessons.Astra.PgroupsNormalisersGrow1.Shared
import Arche.Lessons.Astra.PgroupsNormalisersGrow1.Up
import Arche.Lessons.Astra.PgroupsNormalisersGrow1.Example

namespace Arche.Lessons.Astra.PgroupsNormalisersGrow1.Climb
open Shared
variable {G : Type*} [Group G] {p n : ℕ} [Fact p.Prime]

/-- Induct on the missing exponent, prepending a step inside the normaliser. -/
theorem climb [Finite G] (hG : Nat.card G = p^n) (d : ℕ) (H : Subgroup G)
    (k : ℕ) (hc : Nat.card H = p^k) (hd : k+d = n) : Chain p k d H ⊤ := by
  induction d generalizing k H with
  | zero =>
    have h : H = ⊤ := H.eq_top_of_card_eq (by rw [hc,hG,← hd,Nat.add_zero])
    rw [← h]
    exact zero hc
  | succ d ih =>
    obtain ⟨K,hk,norm,card⟩ := Up.step hG H hc (by omega)
    obtain ⟨f,h0,ht,sz,steps⟩ := ih K (k+1) card (by omega)
    let g : ℕ → Subgroup G := fun i => Nat.casesOn i H f
    refine ⟨g,rfl,ht,?_,?_⟩
    · rintro (_|i) hi
      · exact hc
      · change Nat.card (f i) = _
        rw [sz i (by omega),show k+1+i = k+i.succ by omega]
    · rintro (_|i) hi
      · change H < f 0 ∧ (H.subgroupOf (f 0)).Normal ∧ H.relIndex (f 0) = p
        rw [h0]
        exact ⟨hk,norm,index hk.le hc card⟩
      · exact steps i (by omega)

theorem certificate (hG : Nat.card G = p^n) : Result p n G ∧ Example.Warning := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact ⟨conclude hG (fun H k hc hk => climb hG _ H k hc (by omega)), Example.example_valid⟩

end Arche.Lessons.Astra.PgroupsNormalisersGrow1.Climb
