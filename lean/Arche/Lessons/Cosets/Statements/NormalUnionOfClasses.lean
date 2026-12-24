import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups

namespace Arche.Lessons.Cosets.Statements.NormalUnionOfClasses

open Arche.Lessons.Cosets.NormalSubgroups (normalityConjugation normalityClass normalityConjugationOne normalityConjugationProduct normalityClassContainsOwnPoint normalityClassRenamed internalClasses normalityClassOfIdentity normalSubgroupClassPartition)

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

private theorem normalSubgroupDisjointUnionOfClasses (H : Subgroup G) (hn : H.Normal) :
    (H : Set G) = ⋃ C ∈ internalClasses H, C ∧
      (internalClasses H).PairwiseDisjoint id ∧ ({1} : Set G) ∈ internalClasses H := by
  have incl (x : H) : normalityClass x.val ⊆ H := by
    rintro y ⟨g, hg⟩
    rw [← hg]
    exact hn.conj_mem x.val x.property g
  refine ⟨?_, ?_, ⟨⟨1, H.one_mem⟩, normalityClassOfIdentity⟩⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨normalityClass x, ⟨⟨x, hx⟩, rfl⟩, normalityClassContainsOwnPoint x⟩
    · rintro ⟨_, ⟨a, rfl⟩, hx⟩
      exact incl a hx
  · rintro A ⟨a, rfl⟩ B ⟨b, rfl⟩ neq
    apply Set.disjoint_left.mpr
    intro z za zb
    exact neq ((normalityClassRenamed za).symm.trans (normalityClassRenamed zb))

private theorem finiteNormalSubgroupClassSum (H : Subgroup G) [Finite H] (hn : H.Normal) :
    ∃ _instances : Fintype (internalClasses H),
      (∀ C : internalClasses H, Finite C.val) ∧
      (∃ C : internalClasses H, C.val = {(1 : G)} ∧ Nat.card C.val = 1) ∧
      Nat.card H = ∑ C : internalClasses H, Nat.card C.val := by
  let onto : H → internalClasses H := fun x => ⟨normalityClass x.val, x, rfl⟩
  have surjective : Function.Surjective onto := by
    rintro ⟨S, x, rfl⟩
    exact ⟨x, rfl⟩
  let : Finite (internalClasses H) := Finite.of_surjective _ surjective
  let : Fintype (internalClasses H) := Fintype.ofFinite _
  let f := normalSubgroupClassPartition H hn
  let : ∀ C : internalClasses H, Finite C.val := fun C =>
    Finite.of_injective (fun z : C.val => f ⟨C, z⟩) (by
      intro x y he
      have eq := f.injective he
      exact Subtype.ext (congrArg (fun z : Σ i : internalClasses H, ↥i.val => z.2.val) eq))
  refine ⟨inferInstance, fun _ => inferInstance, ?_, ?_⟩
  · refine ⟨⟨normalityClass (1 : G), ⟨1, H.one_mem⟩, rfl⟩, normalityClassOfIdentity, ?_⟩
    change Nat.card ↑(normalityClass (1 : G)) = 1
    rw [normalityClassOfIdentity]
    exact Set.ncard_singleton _
  · rw [Nat.card_congr f.symm, Nat.card_sigma]

/-- Source: grp.cosets.normal-union-of-classes. -/
theorem normalUnionOfClasses (H : Subgroup G) :
    (H.Normal →
      ((H : Set G) = ⋃ C ∈ internalClasses H, C) ∧
      (internalClasses H).PairwiseDisjoint id ∧
      normalityClass (1 : G) = {1} ∧ ({1} : Set G) ∈ internalClasses H ∧
      (Finite H →
        ∃ _ : Fintype (internalClasses H),
          (∀ C : internalClasses H, Finite C.val) ∧
          (∃ C : internalClasses H, C.val = {(1 : G)} ∧ Nat.card C.val = 1) ∧
          Nat.card H = ∑ C : internalClasses H, Nat.card C.val) ∧
      (Finite G →
        (∃ _ : Fintype (internalClasses H),
          (∀ C : internalClasses H, Finite C.val) ∧
          (∃ C : internalClasses H, C.val = {(1 : G)} ∧ Nat.card C.val = 1) ∧
          Nat.card H = ∑ C : internalClasses H, Nat.card C.val) ∧
        Nat.card H ∣ Nat.card G)) ∧
    (((H : Set G) = ⋃ C ∈ internalClasses H, C) → H.Normal) := by
  constructor
  · intro hn
    obtain ⟨cover, disjoint, identityClass⟩ := normalSubgroupDisjointUnionOfClasses H hn
    refine ⟨cover, disjoint, normalityClassOfIdentity, identityClass, ?_, ?_⟩
    · intro h
      let : Finite H := h
      exact finiteNormalSubgroupClassSum H hn
    · intro h
      let : Finite G := h
      exact ⟨finiteNormalSubgroupClassSum H hn, H.card_subgroup_dvd_card⟩
  · intro cover
    constructor
    intro x hx g
    change normalityConjugation g x ∈ (H : Set G)
    rw [cover]
    exact Set.mem_iUnion.mpr ⟨normalityClass x, Set.mem_iUnion.mpr ⟨⟨⟨x, hx⟩, rfl⟩, ⟨g, rfl⟩⟩⟩

end Arche.Lessons.Cosets.Statements.NormalUnionOfClasses
