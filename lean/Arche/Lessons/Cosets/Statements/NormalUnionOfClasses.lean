import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalUnionOfClasses

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

def normalityConjugation (g x : G) : G := g * x * g⁻¹
def normalityClass (x : G) : Set G := Set.range (fun g => normalityConjugation g x)

private theorem normalityConjugationOne (x : G) : normalityConjugation 1 x = x := by
  simp [normalityConjugation]

private theorem normalityConjugationProduct (g h x : G) :
    normalityConjugation (g * h) x = normalityConjugation g (normalityConjugation h x) := by
  unfold normalityConjugation
  group

private theorem normalityClassContainsOwnPoint (x : G) : x ∈ normalityClass x :=
  ⟨1, normalityConjugationOne x⟩

private theorem normalityClassRenamed {x y : G} (hy : y ∈ normalityClass x) :
    normalityClass y = normalityClass x := by
  obtain ⟨g, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, normalityConjugationProduct h g x⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change normalityConjugation (h * g⁻¹) (normalityConjugation g x) = normalityConjugation h x
    rw [← normalityConjugationProduct, mul_assoc, inv_mul_cancel, mul_one]

abbrev internalClasses (H : Subgroup G) : Set (Set G) :=
  Set.range (fun x : H => normalityClass x.val)

private theorem normalityClassOfIdentity : normalityClass (1 : G) = {1} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    simp [normalityConjugation]
  · intro h
    exact (Set.mem_singleton_iff.mp h).symm ▸ normalityClassContainsOwnPoint 1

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

private noncomputable def normalSubgroupClassPartition (H : Subgroup G) (hn : H.Normal) :
    (Σ C : internalClasses H, ↥C.val) ≃ H :=
  Equiv.ofBijective
    (fun x => ⟨x.2.val, by
      have h := (normalSubgroupDisjointUnionOfClasses H hn).1
      change x.2.val ∈ (H : Set G)
      rw [h]
      exact Set.mem_iUnion.mpr ⟨x.1.val, Set.mem_iUnion.mpr ⟨x.1.property, x.2.property⟩⟩⟩)
    (by
      constructor
      · rintro ⟨C, x⟩ ⟨D, y⟩ same
        have eq : x.val = y.val := congrArg Subtype.val same
        have ce : C = D := by
          apply Subtype.ext
          by_contra ne
          have dis := (normalSubgroupDisjointUnionOfClasses H hn).2.1 C.property D.property ne
          exact Set.disjoint_left.mp dis x.property (eq.symm ▸ y.property)
        subst D
        exact congrArg (Sigma.mk C) (Subtype.ext eq)
      · intro x
        exact ⟨⟨⟨normalityClass x.val, x, rfl⟩, ⟨x.val, normalityClassContainsOwnPoint x.val⟩⟩,
          Subtype.ext rfl⟩)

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
