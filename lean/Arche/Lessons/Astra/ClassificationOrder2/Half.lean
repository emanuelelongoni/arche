import Arche.Lessons.Astra.ClassificationOrder2.Twists
import Arche.Lessons.Astra.ClassificationOrder2.Models
import Arche.Lessons.Astra.ClassificationOrder2.Invariants
import Arche.Lessons.Astra.ClassificationOrder2.Criteria
namespace Arche.Lessons.Astra.ClassificationOrder2.Half
open Shared Subgroup
variable {G H : Type*} [Group G] [Group H] {m t u : ℕ}

lemma invariants (hm : 3 ≤ m) (ho : Odd m) (h : Twist G m t) :
    Nat.card (center G) = (if t = 1 then 2*m else Nat.gcd (t-1) m) ∧
    Nat.card {x : G // orderOf x = 2} = Nat.gcd (t+1) m := by
  obtain ⟨hg,ht,a,b,ha,hb,hc⟩ := h
  exact Invariants.counts hm ho ht hg ha hb hc

lemma distinct (hm : 3 ≤ m) (ho : Odd m) (h : Twist G m t) (k : Twist H m u)
    (e : G ≃* H) : t = u := by
  have f := Nat.card_congr ((center G).equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  have he : (center G).map e.toMonoidHom = center H := map_center_eq e
  rw [he,(invariants hm ho h).1,(invariants hm ho k).1] at f
  have bound (s : ℕ) := Nat.le_of_dvd ho.pos (Nat.gcd_dvd_right (s-1) m)
  split_ifs at f with ht hu hu
  · exact ht.trans hu.symm
  · have := bound u; omega
  · have := bound t; omega
  have a := (Roots.split hm ho h.2.1 (square h)).2
  have b := (Roots.split hm ho k.2.1 (square k)).2
  rw [f] at a
  have hp : 0 < Nat.gcd (u-1) m := Nat.gcd_pos_of_pos_right _ ho.pos
  exact (Roots.solutions hm ho).1.injOn ⟨h.2.1,square h⟩ ⟨k.2.1,square k⟩
    (Prod.ext f (Nat.mul_left_cancel hp (a.trans b.symm)))

theorem certificate :
    (type_of% (@Twists.hasTwist)) ∧ (type_of% (@Twists.acts)) ∧
    (type_of% (@Shared.square)) ∧ (type_of% (@Roots.solutions)) ∧
    (type_of% (@Models.cyclic)) ∧ (type_of% (@Models.mix)) ∧
    (type_of% (@Models.polygon)) ∧ (type_of% (@equivalent)) ∧
    (type_of% (@invariants)) ∧ (type_of% (@distinct)) ∧ (type_of% (@Criteria.iffCyclic)) :=
  ⟨@Twists.hasTwist,@Twists.acts,@Shared.square,@Roots.solutions,@Models.cyclic,@Models.mix,
    @Models.polygon,@equivalent,@invariants,@distinct,@Criteria.iffCyclic⟩

end Arche.Lessons.Astra.ClassificationOrder2.Half
