import Arche.Lessons.Astra.ClassificationOrder1.Models
import Arche.Lessons.Astra.ClassificationOrder1.Branch
import Arche.Lessons.Astra.ClassificationOrder1.Cube
import Arche.Lessons.Astra.ClassificationOrder1.Square


namespace Arche.Lessons.Astra.ClassificationOrder1.Largest

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [Group G]
open Models Shared

set_option maxHeartbeats 800000 in
theorem certificate (n : Nat.card G = 8) : Classification G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  apply complete
  rcases splitOrders n with ⟨x,hx⟩|h|⟨h,a,ha⟩
  · have := isCyclic_of_orderOf_eq_card x (hx.trans n.symm)
    exact ⟨0,show Nonempty (G ≃* C 8) from ⟨mulEquivOfCyclicCardEq (by rw [n]; simp)⟩⟩
  · have com : ∀ x y : G, x*y = y*x := elementary h
    let inst : CommGroup G := { ‹Group G› with mul_comm := com }
    exact ⟨2,Cube.cube n h⟩
  obtain ⟨b,hb⟩ := exists_outside (n := 4) (by decide) n ha
  have hi := index_half (n := 4) (by decide) n ha
  rcases (two_facts (b := b) n ha h).1 with e|e
  · have com : ∀ x y : G, x*y = y*x := comm_of_half hi hb (mul_inv_eq_iff_eq_mul.mp e)
    let inst : CommGroup G := { ‹Group G› with mul_comm := com }
    exact ⟨1,Square.productCase n h a ha⟩
  have nc : ¬ Comm G := by
    intro c
    rw [c b a,mul_inv_cancel_right] at e
    have eq : a^2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr e
    have := orderOf_dvd_of_pow_eq_one eq
    rw [ha] at this
    contradiction
  exact Models.last (Branch.conclude n ⟨⟨a,ha⟩,inverted n nc h⟩)

end Arche.Lessons.Astra.ClassificationOrder1.Largest
