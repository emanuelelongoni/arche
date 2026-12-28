import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Correspondence
noncomputable section
open QuotientGroup
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

theorem threeCosets (hG : Nat.card G = 48) (hN : Nat.card N = 4)
    (K : Subgroup (G ⧸ N)) (hK : Nat.card K = 3) :
    let H := K.comap (mk' N)
    Nat.card H = 12 ∧ H.index = 4 ∧ K.index = 4 := by
  have a := N.index_mul_card
  rw [hN,hG] at a
  have b := K.index_mul_card
  rw [hK,← Subgroup.index_eq_card] at b
  have c := (K.comap (mk' N)).index_mul_card
  have hi := K.index_comap_of_surjective (mk'_surjective N)
  have hk : K.index = 4 := by omega
  rw [hi,hk,hG] at c
  exact ⟨by omega,hi.trans hk,hk⟩

theorem oneContains (H K : Subgroup G) (hK : N ≤ K)
    (h : H.map (mk' N) ≤ K.map (mk' N)) : H ≤ K := by
  have a := Subgroup.map_le_iff_le_comap.mp h
  rwa [comap_map_mk',sup_eq_right.mpr hK] at a

theorem isomorphic (M : Subgroup G) [M.Normal] (e : G ⧸ N ≃* G ⧸ M) :
    Nat.card {H : Subgroup G // N ≤ H} = Nat.card {H : Subgroup G // M ≤ H} :=
  Nat.card_congr (((comapMk'OrderIso N).symm.trans e.mapSubgroup).trans
    (comapMk'OrderIso M)).toEquiv
end
end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Correspondence
