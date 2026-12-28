import Arche.Developments.SylowExistenceFullPowerSubgroup.Claim01

namespace Arche.Lessons.Astra.ClaimsDevGrpSylowExistenceFullPowerSubgroup1.Cosets
open Arche.Developments.SylowExistenceFullPowerSubgroup.Check04 MulAction Set
open scoped Pointwise Classical

variable {G : Type*} [Group G] [Finite G] {k : ℕ}

def cosets (k : ℕ) (H : Subgroup G) : Set (powersetCard G k) :=
  {T | ∃ g : G, g • (H : Set G) = (T : Set G)}

omit [Finite G] in
lemma identify (T : powersetCard G k) (H : Subgroup G) (ht : (T : Set G) = H) :
    orbit G T = cosets k H := by
  ext U
  change (∃ g : G, g • T = U) ↔ ∃ g : G, g • (H : Set G) = (U : Set G)
  refine exists_congr fun g => ?_
  rw [← ht, ← translate, SetLike.coe_injective.eq_iff]

theorem certificate (hk : k ∣ Nat.card G) :
    (∀ S : powersetCard G k, Nat.card G / k ≤ Nat.card (orbit G S) ∧
      (Nat.card (orbit G S) = Nat.card G / k ↔
        ∃! H : Subgroup G, Nat.card H = k ∧ orbit G S = cosets k H)) ∧
    (∀ H : Subgroup G, Nat.card H = k → ∃ S : powersetCard G k,
      orbit G S = cosets k H ∧ Nat.card (orbit G S) = Nat.card G / k) := by
  have pos := Nat.pos_of_dvd_of_pos hk Nat.card_pos
  have total := Nat.div_mul_cancel hk
  have realize (H : Subgroup G) (hh : Nat.card H = k) :
      ∃ S : powersetCard G k, orbit G S = cosets k H ∧
        Nat.card (orbit G S) = Nat.card G / k := by
    obtain ⟨S, hs⟩ := (subsets G k).2.1 H hh
    refine ⟨S, identify S H hs, Nat.eq_of_mul_eq_mul_right pos ?_⟩
    have e := product (G := G) S
    rw [stab, hs, stabilizer_subgroup, hh] at e
    exact e.trans total.symm
  refine ⟨fun S => ⟨?_, ?_⟩, realize⟩
  · have d : Nat.card (stabilizer G S) ∣ k := by
      rw [stab]
      exact (freeCount (S : Set G) (toFinite _)).trans (dvd_of_eq (powersetCard.ncard_eq S))
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [total, ← product (G := G) S]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd pos d)
  constructor
  · intro small
    obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero ((powersetCard.ncard_eq S).trans_ne pos.ne')
    let T := s⁻¹ • S
    have same : orbit G T = orbit G S := orbit_eq_iff.mpr ⟨s⁻¹, rfl⟩
    have one : (1 : G) ∈ (T : Set G) := by
      rw [show (T : Set G) = s⁻¹ • (S : Set G) from translate _ _]
      simpa using (smul_mem_smul_set (a := s⁻¹) hs)
    let H := stabilizer G T
    have order : Nat.card H = k := by
      have e := product (G := G) T
      rw [same, small] at e
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hk) pos)
        (e.trans total.symm)
    have inside : (H : Set G) ⊆ (T : Set G) := by
      intro h hh
      have e : h • (T : Set G) = T := by rw [← translate, mem_stabilizer_iff.mp hh]
      simpa using e.subset (smul_mem_smul_set one)
    have ht : (T : Set G) = H :=
      (eq_of_subset_of_ncard_le inside ((powersetCard.ncard_eq T).trans order.symm).le).symm
    refine ⟨H, ⟨order, same.symm.trans (identify T H ht)⟩, ?_⟩
    rintro K ⟨_, he⟩
    have mem : T ∈ cosets k K := by rw [← he, ← same]; exact mem_orbit_self _
    obtain ⟨g, hg⟩ := mem
    rw [← hg, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_one] at one
    have fixed : g • (K : Set G) = K := by
      rw [← mem_stabilizer_iff, stabilizer_subgroup]
      exact inv_mem_iff.mp one
    exact SetLike.coe_injective (fixed.symm.trans (hg.trans ht))
  · rintro ⟨H, ⟨hh, he⟩, _⟩
    obtain ⟨T, ht, size⟩ := realize H hh
    rw [he, ← ht, size]

end Arche.Lessons.Astra.ClaimsDevGrpSylowExistenceFullPowerSubgroup1.Cosets
