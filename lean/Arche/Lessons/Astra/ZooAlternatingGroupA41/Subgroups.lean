import Arche.Drills.Claims.AlternatingFour
import Arche.Lessons.CertFour.PermSmall.Shared


namespace Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups

open Arche.Drills.Claims.AlternatingFour
open Arche.Lessons.CertFour.PermSmall.Shared (VA mem_VA mem_V card_VA d1 d2 d3)

theorem squares {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) (g : G) :
    g ^ 2 ∈ H := by
  by_cases hg : g ∈ H
  · exact H.pow_mem hg _
  have card : Nat.card (G ⧸ H) = 2 := hi
  let : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have outside (y : G) (hy : y ∉ H) : g⁻¹ * y ∈ H := by
    by_contra hn
    have lt : 2 < Nat.card (G ⧸ H) := by
      rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
      refine ⟨((1 : G) : G ⧸ H), (g : G ⧸ H), (y : G ⧸ H), ?_, ?_, ?_⟩ <;>
        rw [Ne, QuotientGroup.eq]
      · simpa using hg
      · simpa using hy
      · exact hn
    omega
  by_contra h2
  exact hg (by simpa [pow_two] using outside _ h2)

end Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups
