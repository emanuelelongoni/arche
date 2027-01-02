import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Hexagon
open Subgroup MulAction DihedralGroup
abbrev D := DihedralGroup 6

-- On vertices numbered modulo six, sr i sends x to -x-i. Thus sr 0 fixes
-- vertices 0 and 3, while sr 3 interchanges 1 with 2 and 4 with 5.
def mirror (i : ZMod 6) := Subgroup.zpowers (sr i)

lemma pair (i : ZMod 6) (x : D) : x ∈ mirror i ↔ x = 1 ∨ x = sr i := by
  rw [mirror,mem_zpowers_iff_mem_range_orderOf,orderOf_sr]
  rw [show Finset.range 2 = {0,1} by decide]
  simp [or_comm]

lemma two (i : ZMod 6) : Nat.card (mirror i) = 2 := by
  rw [mirror,Nat.card_zpowers,orderOf_sr]

def four (x : D) : Prop := x = 1 ∨ x = r 3 ∨ x = sr 0 ∨ x = sr 3

def cross : Subgroup D where
  carrier := {x | four x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    exact (show ∀ {x y : D}, four x → four y → four (x*y) by unfold four; decide +kernel)
  inv_mem' := by
    exact (show ∀ {x : D}, four x → four x⁻¹ by unfold four; decide +kernel)

lemma cross_card : Nat.card cross = 4 := by
  change Nat.card {x : D // four x} = 4
  unfold four
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  decide +kernel

lemma distinct (g : D) : g⁻¹ * sr 3 * g ∉ mirror 0 := by
  rw [pair]
  exact (show ∀ u : D, ¬(u⁻¹ * sr 3 * u = 1 ∨ u⁻¹ * sr 3 * u = sr 0) by decide +kernel) g

lemma not_conj : ¬ ∃ g : D, (mirror 0).map (MulAut.conj g).toMonoidHom = mirror 3 := by
  rintro ⟨g,h⟩
  have m : sr 3 ∈ mirror 3 := Subgroup.mem_zpowers _
  rw [← h] at m
  obtain ⟨y,hy,he⟩ := m
  change g * y * g⁻¹ = sr 3 at he
  apply distinct g
  rw [← he]
  simpa [mul_assoc] using hy

lemma no_coset : ¬ (fixedPoints (mirror 3) (D ⧸ mirror 0)).Nonempty := by
  rintro ⟨x,hx⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have h := hx (⟨sr 3,Subgroup.mem_zpowers _⟩ : mirror 3)
  change ((sr 3 * g : D) : D ⧸ mirror 0) = (g : D ⧸ mirror 0) at h
  apply distinct g
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h.symm

theorem two_in_the_same_sylow :
    ∃ S : Sylow 2 D, (S : Subgroup D) = cross ∧ Nat.card S = 4 ∧
      mirror 0 ≤ S.toSubgroup ∧ mirror 3 ≤ S.toSubgroup ∧
      Nat.card (mirror 0) = 2 ∧ Nat.card (mirror 3) = 2 ∧
      ¬ ∃ g : D, (mirror 0).map (MulAut.conj g).toMonoidHom = mirror 3 := by
  have hc : IsPGroup 2 cross := IsPGroup.of_card (n := 2) cross_card
  have hi : cross.index = 3 := by rw [index_eq_card_div,cross_card,DihedralGroup.nat_card]
  refine ⟨hc.toSylow (by rw [hi]; decide),rfl,cross_card,zpowers_le.mpr ?_,zpowers_le.mpr ?_,
    two _,two _,not_conj⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem too_small :
    (∀ {G : Type*} [Group G] [Finite G] (p : ℕ), p.Prime → ∀ S T : Subgroup G,
      Nat.card S = p → Nat.card T = p →
      (∀ t : T, ∀ g : G, t • (g : G ⧸ S) = ((t.val * g : G) : G ⧸ S)) ∧
      (∀ x : G ⧸ S, Nat.card (orbit T x) ∣ p ∧
        (Nat.card (orbit T x) = 1 ∨ Nat.card (orbit T x) = p)) ∧
      Nat.card (G ⧸ S) = Nat.card G / p ∧
      (¬ p ∣ Nat.card (G ⧸ S) → (fixedPoints T (G ⧸ S)).Nonempty) ∧
      (∀ g : G, (g : G ⧸ S) ∈ fixedPoints T (G ⧸ S) →
        (∀ t ∈ T, g⁻¹ * t * g ∈ S) ∧ S.map (MulAut.conj g).toMonoidHom = T)) ∧
    (Nat.card (mirror 0) = 2 ∧ Nat.card (mirror 3) = 2 ∧
      Nat.card (D ⧸ mirror 0) = 6 ∧ 2 ∣ Nat.card (D ⧸ mirror 0) ∧
      ¬ (fixedPoints (mirror 3) (D ⧸ mirror 0)).Nonempty ∧
      ¬ ∃ g : D, (mirror 0).map (MulAut.conj g).toMonoidHom = mirror 3) := by
  constructor
  · intro G _ _ p hp S T hs ht
    refine ⟨fun _ _ => rfl,?_,?_,?_,?_⟩
    · intro x
      have dvd : Nat.card (orbit T x) ∣ p := by
        rw [← ht,← Nat.card_congr (orbitProdStabilizerEquivGroup T x),Nat.card_prod]
        exact dvd_mul_right _ _
      exact ⟨dvd,(Nat.dvd_prime hp).mp dvd⟩
    · rw [← S.index_eq_card,S.index_eq_card_div,hs]
    · have : Fact p.Prime := ⟨hp⟩
      have hT : IsPGroup p T := IsPGroup.of_card (n := 1) (by rwa [pow_one])
      exact hT.nonempty_fixed_point_of_prime_not_dvd_card _
    · intro g hg
      have main (t : G) (h : t ∈ T) : g⁻¹ * t * g ∈ S := by
        rw [mul_assoc]
        exact QuotientGroup.eq.mp (hg ⟨t,h⟩).symm
      refine ⟨main,Eq.symm (eq_of_le_of_card_ge ?_ ?_)⟩
      · intro t h
        exact ⟨_,main t h,by change g * (g⁻¹*t*g) * g⁻¹ = t; group⟩
      · rw [card_map_of_injective (MulAut.conj g).injective,hs,ht]
  · have h : Nat.card (D ⧸ mirror 0) = 6 := by
      rw [← index_eq_card,index_eq_card_div,two,DihedralGroup.nat_card]
    exact ⟨two _,two _,h,by rw [h]; decide,no_coset,not_conj⟩

end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Hexagon
