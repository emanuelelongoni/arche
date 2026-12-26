import Arche.Lessons.PGroups.CentralisersAndClassNumber
import Arche.Lessons.Catalogue.Actions.CommutingProbability

namespace Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Classes

open Subgroup Arche.Lessons.PGroups.CentralisersAndClassNumber
open Arche.Lessons.Catalogue.Actions.CommutingProbability

theorem certificate {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (ord : Nat.card G = p ^ 3) (na : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧
    (∀ x : G, x ∉ center G →
      centralizer ({x} : Set G) = zpowers x ⊔ center G ∧
      Nat.card (centralizer ({x} : Set G)) = p ^ 2 ∧
      Nat.card (ConjClasses.mk x).carrier = p) ∧
    (ConjClasses.noncenter G).ncard = p ^ 2 - 1 ∧
    p ^ 3 = p + (p ^ 2 - 1) * p ∧
    Nat.card (ConjClasses G) = p ^ 2 + p - 1 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [ord]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨z, sizes⟩ := (oneElementInOneOut G).2.2 p hp ord na
  refine ⟨z, fun x hx => ⟨?_, sizes x hx⟩, ?_⟩
  · have low : center G < zpowers x ⊔ center G :=
      lt_of_le_not_ge le_sup_right fun h => hx ((le_sup_left.trans h) (mem_zpowers x))
    have incl : zpowers x ⊔ center G ≤ centralizer ({x} : Set G) :=
      sup_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)) (center_le_centralizer _)
    have bound := prime_gap hp ord low
    rw [z, ← pow_two] at bound
    exact (eq_of_le_of_card_ge incl (by rw [(sizes x hx).1]; exact bound)).symm
  · have total := class_equation (G := G)
    have sum : ∑ C ∈ outer G, C.carrier.ncard = (outer G).card * p := by
      rw [← smul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun c hc => ?_
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      have out : ConjClasses.mk x ∈ ConjClasses.noncenter G := by
        simpa [outer] using hc
      exact (sizes x (fun h => (ConjClasses.mk_bijOn G).mapsTo h out)).2
    rw [sum, z, ord] at total
    have key : (outer G).card + 1 = p ^ 2 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (by rw [add_mul, one_mul, add_comm, total]; ring)
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), card_classes, z]
    change (outer G).card = _ ∧ _
    have cnt : p ^ 2 - 1 = (outer G).card := by omega
    rw [cnt]
    exact ⟨rfl, total.symm, by omega⟩

end Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Classes
