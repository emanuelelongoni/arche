import Arche.Lessons.PGroups.CentralisersAndClassNumber
import Mathlib.GroupTheory.GroupAction.CardCommute

namespace Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Pairs

open Subgroup Arche.Lessons.PGroups.CentralisersAndClassNumber

theorem certificate {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (ord : Nat.card G = p ^ 3) (na : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (ConjClasses G) = p ^ 2 + p - 1 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [ord]; exact pow_ne_zero _ hp.ne_zero)
  let _ := Fintype.ofFinite G
  obtain ⟨z, sizes⟩ := (oneElementInOneOut G).2.2 p hp ord na
  -- Burnside for conjugation counts pairs of commuting elements.
  let f (x : G) := Nat.card (centralizer ({x} : Set G))
  have pairs : Nat.card (ConjClasses G) * Nat.card G = ∑ x, f x := by
    rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype Commute), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun y =>
      show Commute x y ↔ y ∈ centralizer ({x} : Set G) from
        ⟨fun h => mem_centralizer_singleton_iff.mpr h.symm.eq,
         fun h => (mem_centralizer_singleton_iff.mp h).symm⟩)
  let T := Finset.univ.filter fun x : G => x ∈ center G
  let U := Finset.univ.filter fun x : G => x ∉ center G
  have t : T.card = p := by
    rw [← z, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have u : T.card + U.card = p ^ 3 := by
    rw [← ord, Nat.card_eq_fintype_card]
    exact Finset.card_filter_add_card_filter_not (fun x : G => x ∈ center G)
  have s : ∑ x ∈ T, f x = T.card * p ^ 3 := by
    rw [← smul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun x hx => ?_
    have h : centralizer ({x} : Set G) = ⊤ := by
      rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
      exact (Finset.mem_filter.mp hx).2
    unfold f
    rw [h, card_top, ord]
  have r : ∑ x ∈ U, f x = U.card * p ^ 2 := by
    rw [← smul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun x hx => (sizes x (Finset.mem_filter.mp hx).2).1
  rw [ord, ← Finset.sum_filter_add_sum_filter_not _ (fun x => x ∈ center G) f, s, r, t] at pairs
  rw [t] at u
  have k : Nat.card (ConjClasses G) + 1 = p ^ 2 + p := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3)
    rw [add_mul, pairs, one_mul]
    linear_combination (norm := ring) p ^ 2 * u
  omega

end Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Pairs
