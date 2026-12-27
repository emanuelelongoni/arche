import Arche.Lessons.Astra.ClassificationOrder2.Table
import Arche.Lessons.Catalogue.Sylow.OrderThirty
namespace Arche.Lessons.Astra.ClassificationOrder2.Counting
open Table Subgroup Arche.Lessons.Catalogue.Sylow

theorem classifyByCounting {G : Type*} [Group G] (hg : Nat.card G = 30) : Conclusion G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨Q⟩ := Sylow.nonempty (p := 5) (G := G)
  -- The catalogue's counting proof excludes 20+24 elements of orders 3 and 5
  -- and constructs the product of P and Q.
  obtain ⟨K,_,cy,n,hk,_,_⟩ := (OrderThirty.byCounting G hg).2.2 P Q
  apply classify hg K hk cy n
  intro L hl
  have idx : L.index = 2 := by
    have f := L.card_mul_index
    rw [hl,hg] at f
    omega
  have incl : K ≤ L := by
    intro x hx
    have odd := Odd.of_dvd_nat (by decide : Odd 15) ((K.orderOf_dvd_natCard hx).trans hk.dvd)
    obtain ⟨r,hr⟩ := odd
    have e : (x^2)^(r+1) = x := by
      rw [← pow_mul,show 2*(r+1) = orderOf x + 1 by omega,pow_succ,pow_orderOf_eq_one,one_mul]
    exact e ▸ L.pow_mem (sq_mem_of_index_two idx x) (r+1)
  exact (eq_of_le_of_card_ge incl (by rw [hl,hk])).symm

end Arche.Lessons.Astra.ClassificationOrder2.Counting
