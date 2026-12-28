import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Proper subgroups have index at least two, and subgroups of index two are normal

`H.index = 2` says that `H` has exactly two left cosets. No group is assumed finite unless it is said.
-/

namespace Arche.Lessons.GroupProofs.Cosets.IndexTwoNormality

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- `gH = H` exactly when `g ∈ H`. -/
theorem coset_one_iff (H : Subgroup G) (g : G) : (g : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]

theorem exists_outside (H : Subgroup G) (proper : H ≠ ⊤) : ∃ g : G, g ∉ H := by
  by_contra! all
  exact proper ((Subgroup.eq_top_iff' H).mpr all)

/-- The bound for finite groups: Lagrange's theorem turns `[G:H] ≥ 2` into `2|H| ≤ |G|`. -/
theorem half_of_two_cosets [Finite G] (H : Subgroup G) (two : 2 ≤ H.index) :
    Nat.card H * 2 ≤ Nat.card G ∧ (Nat.card H * 2 = Nat.card G ↔ H.index = 2) := by
  rw [← H.card_mul_index]
  exact ⟨Nat.mul_le_mul_left _ two,
    fun eq => (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq).symm, fun eq => by rw [eq]⟩

/-- Part 1: an element `g` outside `H` gives the second coset `gH`. -/
theorem two_cosets (H : Subgroup G) (proper : H ≠ ⊤) : 2 ≤ Cardinal.mk (G ⧸ H) := by
  obtain ⟨g, hg⟩ := exists_outside H proper
  exact Cardinal.two_le_iff.mpr ⟨g, (1 : G), fun same => hg ((coset_one_iff H g).mp same)⟩

theorem two_le_index [Finite G] (H : Subgroup G) (proper : H ≠ ⊤) : 2 ≤ H.index := by
  have two := two_cosets H proper
  rw [← Nat.cast_card] at two
  exact_mod_cast two

/-- `grp.cosets.index-two-largest-proper.proof-a-second-coset`. An element outside `H` gives a second
coset; for a finite group Lagrange's theorem then gives `|H| ≤ |G| / 2`, with equality exactly for
index two. The last clause says that the subgroups of index two, if there are any, are the proper
subgroups of largest order. -/
theorem index_two_largest_proper (H : Subgroup G) (proper : H ≠ ⊤) :
    2 ≤ Cardinal.mk (G ⧸ H) ∧
    (Finite G →
      (Nat.card H : ℚ) ≤ Nat.card G / 2 ∧
      ((Nat.card H : ℚ) = Nat.card G / 2 ↔ H.index = 2) ∧
      ((∃ K : Subgroup G, K.index = 2) →
        (H.index = 2 ↔ ∀ K : Subgroup G, K ≠ ⊤ → Nat.card K ≤ Nat.card H))) := by
  refine ⟨two_cosets H proper, fun finite => ?_⟩
  obtain ⟨bound, equality⟩ := half_of_two_cosets H (two_le_index H proper)
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ two_pos]
    exact_mod_cast bound
  · rw [eq_div_iff two_ne_zero, ← equality]
    exact_mod_cast Iff.rfl
  · rintro ⟨M, hM⟩
    constructor
    · intro two K hK
      have := (half_of_two_cosets K (two_le_index K hK)).1
      have := equality.mpr two
      omega
    · intro largest
      have properM : M ≠ ⊤ := by
        rintro rfl
        rw [Subgroup.index_top] at hM
        omega
      have := (half_of_two_cosets M (two_le_index M properM)).2.mpr hM
      have := largest M properM
      exact equality.mp (by omega)

/-- First paragraph of Proof A: there are two left cosets and one is `H`, so for `a ∉ H` the coset
`aH` is the other one, the complement of `H`. -/
theorem left_complement (H : Subgroup G) (two : H.index = 2) {a : G} (ha : a ∉ H) :
    a • (H : Set G) = (H : Set G)ᶜ := by
  obtain ⟨C, -, only⟩ := (Nat.card_eq_two_iff' ((1 : G) : G ⧸ H)).mp two
  have other (x : G) (hx : x ∉ H) : (x : G ⧸ H) = C :=
    only x fun same => hx ((coset_one_iff H x).mp same)
  ext x
  rw [mem_leftCoset_iff, Set.mem_compl_iff]
  change a⁻¹ * x ∈ H ↔ x ∉ H
  rw [← QuotientGroup.eq]
  constructor
  · intro same hx
    exact ha ((coset_one_iff H a).mp (same.trans ((coset_one_iff H x).mpr hx)))
  · exact fun hx => (other a ha).trans (other x hx).symm

/-- Second paragraph of Proof A: there are as many right cosets as left cosets, so two, and one of
them is `H`; hence `Ha` is the complement of `H` for `a ∉ H`. -/
theorem right_complement (H : Subgroup G) (two : H.index = 2) {a : G} (ha : a ∉ H) :
    op a • (H : Set G) = (H : Set G)ᶜ := by
  let mk : G → Quotient (QuotientGroup.rightRel H) := fun x => Quotient.mk _ x
  have same_iff (x y : G) : mk x = mk y ↔ y * x⁻¹ ∈ H :=
    Quotient.eq.trans QuotientGroup.rightRel_apply
  have one_iff (x : G) : mk x = mk 1 ↔ x ∈ H := by
    rw [same_iff, one_mul, H.inv_mem_iff]
  have twoRight : Nat.card (Quotient (QuotientGroup.rightRel H)) = 2 :=
    (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)).trans two
  obtain ⟨C, -, only⟩ := (Nat.card_eq_two_iff' (mk 1)).mp twoRight
  have other (x : G) (hx : x ∉ H) : mk x = C := only _ fun same => hx ((one_iff x).mp same)
  ext x
  rw [mem_rightCoset_iff, Set.mem_compl_iff]
  change x * a⁻¹ ∈ H ↔ x ∉ H
  rw [← same_iff]
  constructor
  · intro same hx
    exact ha ((one_iff a).mp (same.trans ((one_iff x).mpr hx)))
  · exact fun hx => (other a ha).trans (other x hx).symm

/-- The claim of `grp.cosets.index-two-normal` for a subgroup `H`: outside cosets on both sides are
the complement, the group is the disjoint union of `H` and `aH`, the left cosets and the right cosets
are the same two sets, and `H` is normal, with `gHg⁻¹ = H` for every `g`. -/
def IndexTwoNormalClaim (H : Subgroup G) : Prop :=
  (∀ a : G, a ∉ H → a • (H : Set G) = (H : Set G)ᶜ ∧ op a • (H : Set G) = (H : Set G)ᶜ ∧
    Disjoint (H : Set G) (a • (H : Set G)) ∧ (H : Set G) ∪ a • (H : Set G) = Set.univ) ∧
  ((H : Set G) ≠ (H : Set G)ᶜ ∧
    Set.range (fun a : G => a • (H : Set G)) = {(H : Set G), (H : Set G)ᶜ} ∧
    Set.range (fun a : G => op a • (H : Set G)) = {(H : Set G), (H : Set G)ᶜ}) ∧
  H.Normal ∧ ∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H

/-- Bookkeeping shared by the two proofs: the complement formulas and normality give all clauses. -/
theorem assemble (H : Subgroup G) (two : H.index = 2)
    (left : ∀ a : G, a ∉ H → a • (H : Set G) = (H : Set G)ᶜ)
    (right : ∀ a : G, a ∉ H → op a • (H : Set G) = (H : Set G)ᶜ) (normal : H.Normal) :
    IndexTwoNormalClaim H := by
  obtain ⟨b, hb⟩ := exists_outside H (by
    rintro rfl
    rw [Subgroup.index_top] at two
    omega)
  refine ⟨fun a ha => ?_, ⟨?_, ?_, ?_⟩, normal, fun g => ?_⟩
  · refine ⟨left a ha, right a ha, ?_⟩
    rw [left a ha]
    exact ⟨disjoint_compl_right, Set.union_compl_self _⟩
  · intro same
    have one : (1 : G) ∈ (H : Set G) := H.one_mem
    have : (1 : G) ∈ (H : Set G)ᶜ := same ▸ one
    exact this one
  · ext S
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a ∈ H
      · exact Or.inl (leftCoset_mem_leftCoset H ha)
      · exact Or.inr (left a ha)
    · rintro (rfl | rfl)
      · exact ⟨1, leftCoset_mem_leftCoset H H.one_mem⟩
      · exact ⟨b, left b hb⟩
  · ext S
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a ∈ H
      · exact Or.inl (rightCoset_mem_rightCoset H ha)
      · exact Or.inr (right a ha)
    · rintro (rfl | rfl)
      · exact ⟨1, rightCoset_mem_rightCoset H H.one_mem⟩
      · exact ⟨b, right b hb⟩
  · ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact normal.conj_mem h hh g
    · intro hx
      exact ⟨g⁻¹ * x * g, by simpa using normal.conj_mem x hx g⁻¹, by group⟩

/-- `grp.cosets.index-two-normal.proof-complement-is-the-other-coset`. For `a ∉ H` both `aH` and `Ha`
are the complement of `H`, and for `a ∈ H` both are `H`; so left and right cosets agree, which is a
form of normality. -/
theorem index_two_normal_by_complements (H : Subgroup G) (two : H.index = 2) :
    IndexTwoNormalClaim H := by
  refine assemble H two (fun a => left_complement H two) (fun a => right_complement H two) ?_
  refine (normal_iff_eq_cosets H).mpr fun g => ?_
  by_cases hg : g ∈ H
  · rw [leftCoset_mem_leftCoset H hg, rightCoset_mem_rightCoset H hg]
  · rw [left_complement H two hg, right_complement H two hg]

/-- The chase: if `ghg⁻¹` escaped from `H` it would lie in `gH`, and then `g⁻¹ ∈ H`. -/
theorem conjugate_stays (H : Subgroup G) (two : H.index = 2) (g h : G) (hh : h ∈ H) :
    g * h * g⁻¹ ∈ H := by
  by_cases hg : g ∈ H
  · exact H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)
  by_contra escaped
  have inOther : g * h * g⁻¹ ∈ g • (H : Set G) := by
    rw [left_complement H two hg]
    exact escaped
  obtain ⟨k, hk, eq⟩ := inOther
  have eq' : g * k = g * (h * g⁻¹) := Eq.trans eq (mul_assoc g h g⁻¹)
  have cancelled : k = h * g⁻¹ := mul_left_cancel eq'
  have inverse : g⁻¹ ∈ H := by
    rw [eq_inv_mul_of_mul_eq cancelled.symm]
    exact H.mul_mem (H.inv_mem hh) hk
  exact hg (inv_inv g ▸ H.inv_mem inverse)

/-- `grp.cosets.index-two-normal.proof-chase-a-conjugate`. Normality is proved first, by chasing one
conjugate, with left cosets only; then `Ha = (aHa⁻¹)a = aH` gives the statement on right cosets. -/
theorem index_two_normal_by_chasing (H : Subgroup G) (two : H.index = 2) :
    IndexTwoNormalClaim H := by
  have normal : H.Normal := ⟨fun h hh g => conjugate_stays H two g h hh⟩
  refine assemble H two (fun a => left_complement H two) (fun a ha => ?_) normal
  rw [← left_complement H two ha]
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨a⁻¹ * h * a, by simpa using normal.conj_mem h hh a⁻¹, ?_⟩
    change a * (a⁻¹ * h * a) = h * a
    group
  · rintro ⟨h, hh, rfl⟩
    refine ⟨a * h * a⁻¹, normal.conj_mem h hh a, ?_⟩
    change a * h * a⁻¹ * a = a * h
    group

end Arche.Lessons.GroupProofs.Cosets.IndexTwoNormality
