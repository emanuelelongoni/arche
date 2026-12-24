import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Tactic

namespace Arche.Developments.SylowOrderPqHowManyGroups.Check01

open Subgroup

/-- If the order `n` of a finite group has no common factor with `φ(n)`, the group is cyclic. The
order is squarefree, so the commutator subgroup `K` is cyclic; the group acts on `K` by conjugation
through a group whose order divides both `n` and `φ(n)`, hence trivially; so `K` is central, the
group is nilpotent, and a nilpotent group of squarefree order is cyclic. -/
theorem cyclic_of_coprime_totient {G : Type*} [Group G] [Finite G]
    (h : (Nat.card G).Coprime (Nat.card G).totient) : IsCyclic G := by
  have sq : Squarefree (Nat.card G) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have h1 : p ∣ (Nat.card G).totient := by
      have := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_mul_of_dvd dvd_rfl] at this
      exact (dvd_mul_right _ _).trans this
    exact hp.one_lt.ne' (Nat.dvd_one.mp (h ▸ Nat.dvd_gcd ((dvd_mul_right _ _).trans hd) h1))
  have : IsZGroup G := IsZGroup.of_squarefree sq
  have hK : IsCyclic (commutator G) := IsZGroup.isCyclic_commutator G
  let f : G →* MulAut (commutator G) := MulAut.conjNormal
  have hr : Nat.card f.range = 1 := by
    have h1 : Nat.card f.range ∣ Nat.card G := card_range_dvd f
    have h2 : Nat.card f.range ∣ (Nat.card G).totient := by
      refine (card_subgroup_dvd_card _).trans ?_
      rw [IsCyclic.card_mulAut]
      exact Nat.totient_dvd_of_dvd (card_subgroup_dvd_card _)
    exact Nat.dvd_one.mp (h ▸ Nat.dvd_gcd h1 h2)
  have hc : commutator G ≤ center G := by
    intro k hk
    rw [mem_center_iff]
    intro g
    have h1 : f g = 1 := by
      have h0 : f g ∈ f.range := ⟨g, rfl⟩
      rwa [card_eq_one.mp hr, mem_bot] at h0
    have h2 := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨k, hk⟩)
    have h3 : g * k * g⁻¹ = k := by simpa [f] using h2
    exact mul_inv_eq_iff_eq_mul.mp h3
  have : Group.IsNilpotent (G ⧸ commutator G) :=
    inferInstanceAs (Group.IsNilpotent (Group.Abelianization G))
  have : Group.IsNilpotent G :=
    isNilpotent_of_ker_le_center (QuotientGroup.mk' (commutator G))
      (by rwa [QuotientGroup.ker_mk'])
  infer_instance

/-- Every group with `35` elements has exactly `24` elements of order `35`. -/
theorem certificate {G : Type*} [Group G] (hG : Nat.card G = 35) :
    Nat.card {g : G // orderOf g = 35} = 24 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype G := Fintype.ofFinite G
  have : IsCyclic G := cyclic_of_coprime_totient (by rw [hG]; decide)
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient]
  · decide
  · rw [← Nat.card_eq_fintype_card, hG]

end Arche.Developments.SylowOrderPqHowManyGroups.Check01
