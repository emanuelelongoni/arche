import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check10

open QuotientGroup

theorem certificate {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (S : Subgroup (G ⧸ N)) (g : Nat.card G = 120) (n : Nat.card N = 6)
    (s : Nat.card S = 4) :
    let H := S.comap (mk' N)
    Nat.card (G ⧸ N) = 20 ∧ Nat.card (H.map (mk' N)) = 4 ∧
    Nat.card H = 24 ∧ H.index = 5 := by
  intro H
  have a := N.index_mul_card
  rw [n, g, Subgroup.index_eq_card] at a
  have b := S.index_mul_card
  rw [s] at b
  have c := H.index_mul_card
  have i : H.index = S.index := S.index_comap_of_surjective (mk'_surjective N)
  have hi : H.index = 5 := by omega
  rw [hi, g] at c
  have e : H.map (mk' N) = S :=
    Subgroup.map_comap_eq_self_of_surjective (mk'_surjective N) S
  rw [e]
  exact ⟨by omega, s, by omega, hi⟩

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check10
