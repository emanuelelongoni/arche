import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Shared
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Sylows
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Direct
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.IndexTwo

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Centralizer
open Shared Shared.Label Subgroup

theorem certificate {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h : 5 ≤ p) (hc : Nat.card G = 4*p) : Classification p G := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  obtain ⟨unique,normal,a,Q,χ,ha,hq,tw,ker,gen⟩ := Sylows.setup h hc
  refine conclude h unique normal ?_
  have eq : χ.ker = centralizer (zpowers a : Set G) := by
    ext g
    rw [MonoidHom.mem_ker,ker,mem_centralizer_iff]
    constructor
    · intro c x hx
      obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hx
      exact (c.symm.zpow_left i).eq
    exact fun e => (e a (mem_zpowers a)).symm
  have r := restrictRange a Q χ ((ker a).mpr (Commute.refl _)) gen
  have dvd := card_range_dvd (χ.comp Q.subtype)
  rw [r,hq,← index_ker,eq] at dvd
  have d := possibilities dvd
  rw [← eq,index_ker] at d
  rcases d with one|two|four
  · have small := (Nat.card_eq_one_iff_unique.mp one).1
    have c (q : Q) : Commute q.val a := (ker _).mp (congrArg Subtype.val
      (Subsingleton.elim (χ.rangeRestrict q.val) 1))
    rcases Direct.classify h hc a ha Q hq c gen with e|e
    · exact ⟨cyclic,e⟩
    exact ⟨product,e⟩
  · rcases IndexTwo.two h hc a ha χ tw ker two with e|e
    · exact ⟨dihedral,e⟩
    exact ⟨dic,e⟩
  obtain ⟨b,hb,ht⟩ := liftGenerator Q hq χ r four
  exact cyclicCase h hc a b ha hb (χ b) (tw b) ht.dvd

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Centralizer
