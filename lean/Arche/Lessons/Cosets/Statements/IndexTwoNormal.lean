import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexTwoNormal

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem chooseOutside (H : Subgroup G) (proper : H ≠ ⊤) : ∃ a : G, a ∉ H := by
  by_contra! h
  exact proper (eq_top_iff.mpr fun x _ => h x)

private theorem indexTwoProper (H : Subgroup G) (idx : H.index = 2) : H ≠ ⊤ := by
  intro eq
  rw [eq, index_top] at idx
  omega

private theorem twoPointExhaustion {X : Type*} [Finite X] (two : Nat.card X = 2)
    {a b : X} (different : a ≠ b) (x : X) : x = a ∨ x = b := by
  classical
  let : Fintype X := Fintype.ofFinite _
  have full : ({a,b} : Finset X) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [different, ← Nat.card_eq_fintype_card, two]
  have m : x ∈ ({a,b} : Finset X) := full.symm ▸ Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using m

private theorem indexTwoLeftExhaustion (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) (x : G ⧸ H) : x = ((1 : G) : G ⧸ H) ∨ x = (a : G ⧸ H) := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  have ne : ((1 : G) : G ⧸ H) ≠ (a : G ⧸ H) := fun eq => outside (by simpa using QuotientGroup.eq.mp eq)
  exact twoPointExhaustion (H.index_eq_card.symm.trans idx) ne x

private theorem indexTwoLeftCosetIsComplement (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) : a • (H : Set G) = (H : Set G)ᶜ := by
  ext x
  change x ∈ a • (H : Set G) ↔ x ∉ H
  constructor
  · intro hm hx
    have ax := (mem_leftCoset_iff a).mp hm
    exact outside (by simpa [mul_assoc] using H.mul_mem hx (H.inv_mem ax))
  · intro hx
    rcases indexTwoLeftExhaustion H idx outside (x : G ⧸ H) with equal | equal
    · exact (hx (by simpa using QuotientGroup.eq.mp equal.symm)).elim
    · exact (mem_leftCoset_iff a).mpr (QuotientGroup.eq.mp equal.symm)

private theorem indexTwoRightCosetIsComplement (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) : op a • (H : Set G) = (H : Set G)ᶜ := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  let right := Quotient (QuotientGroup.rightRel H)
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  let : Finite right := Finite.of_injective _ e.injective
  have two : Nat.card right = 2 := (Nat.card_congr e).trans idx
  have distinct : (⟦(1 : G)⟧ : right) ≠ ⟦a⟧ := fun eq => outside (by
    simpa using (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact eq))
  ext x
  change x ∈ op a • (H : Set G) ↔ x ∉ H
  constructor
  · intro hm hx
    have ax := (mem_rightCoset_iff a).mp hm
    have tmp := H.mul_mem (H.inv_mem ax) hx
    have eq : (x * a⁻¹)⁻¹ * x = a := by group
    exact outside (eq ▸ tmp)
  · intro hx
    rcases twoPointExhaustion two distinct (⟦x⟧ : right) with equal | equal
    · exact (hx (by simpa using (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact equal.symm))).elim
    · exact (mem_rightCoset_iff a).mpr
        ((QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact equal.symm))

/-- Source: grp.cosets.index-two-normal. -/
theorem indexTwoNormal (H : Subgroup G) (idx : H.index = 2) :
    (∀ a : G, a ∉ H → a • (H : Set G) = (H : Set G)ᶜ ∧
      op a • (H : Set G) = (H : Set G)ᶜ ∧
      Disjoint (H : Set G) (a • (H : Set G)) ∧ (H : Set G) ∪ a • (H : Set G) = Set.univ) ∧
    (Set.range (fun a : G => a • (H : Set G)) = {(H : Set G), (H : Set G)ᶜ} ∧
      Set.range (fun a : G => op a • (H : Set G)) = {(H : Set G), (H : Set G)ᶜ}) ∧
    H.Normal ∧ (∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) := by
  obtain ⟨a, ha⟩ := chooseOutside H (indexTwoProper H idx)
  refine ⟨?_, ⟨?_, ?_⟩, normal_of_index_eq_two idx, ?_⟩
  · intro a ha
    rw [indexTwoLeftCosetIsComplement H idx ha, indexTwoRightCosetIsComplement H idx ha]
    exact ⟨rfl, rfl, disjoint_compl_right, Set.union_compl_self _⟩
  · ext s
    constructor
    · rintro ⟨g, rfl⟩
      by_cases hg : g ∈ H
      · simp [leftCoset_mem_leftCoset H hg]
      · simp [indexTwoLeftCosetIsComplement H idx hg]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨1, leftCoset_mem_leftCoset H H.one_mem⟩
      · exact ⟨a, indexTwoLeftCosetIsComplement H idx ha⟩
  · ext s
    constructor
    · rintro ⟨g, rfl⟩
      by_cases hg : g ∈ H
      · simp [rightCoset_mem_rightCoset H hg]
      · simp [indexTwoRightCosetIsComplement H idx hg]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨1, rightCoset_mem_rightCoset H H.one_mem⟩
      · exact ⟨a, indexTwoRightCosetIsComplement H idx ha⟩
  · intro g
    have hn := normal_of_index_eq_two idx
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hn.conj_mem y hy g
    · intro hx
      exact ⟨g⁻¹ * x * g, by simpa using hn.conj_mem x hx g⁻¹, by group⟩

end Arche.Lessons.Cosets.Statements.IndexTwoNormal
