import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Shared
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Sylows
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Direct
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Klein
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Scheme

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Semidirect
open Shared Shared.Label Subgroup
open Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1
open scoped SemidirectProduct

theorem certificate {p : ℕ} [pr : Fact p.Prime] {G : Type*} [Group G]
    (h : 5 ≤ p) (hc : Nat.card G = 4*p) :
    Classification p G ∧
      ∃ (N Q : Subgroup G) (φ : Q →* MulAut N), Nat.card N = p ∧ Nat.card Q = 4 ∧
        (∀ q x, (φ q x).val = q.val * x.val * q.val⁻¹) ∧ Nonempty (G ≃* N ⋊[φ] Q) := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  obtain ⟨unique,normal,a,Q,χ,ha,hq,tw,ker,gen⟩ := Sylows.setup h hc
  have size := (Nat.card_zpowers a).trans ha
  have := normal _ size
  obtain ⟨_,_,φ,law,iso⟩ := Scheme.split (zpowers a) Q (by rw [size,hq,hc,mul_comm])
    (by rw [size,hq]; exact pr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  refine ⟨conclude h unique normal ?_,_,_,φ,size,hq,law,iso⟩
  by_cases cyc : ∃ q : Q, orderOf q = 4
  · obtain ⟨q,ho⟩ := cyc
    have hb := (orderOf_submonoid (H := Q.toSubmonoid) q).trans ho
    exact cyclicCase h hc a q.val ha hb (χ q.val) (tw _) ((orderOf_map_dvd χ q.val).trans hb.dvd)
  by_cases comm : ∀ q : Q, Commute q.val a
  · rcases Direct.classify h hc a ha Q hq comm gen with e|e
    · exact ⟨cyclic,e⟩
    exact ⟨product,e⟩
  exact ⟨dihedral,Klein.classify h hc a ha Q hq χ tw ker cyc comm⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Semidirect
