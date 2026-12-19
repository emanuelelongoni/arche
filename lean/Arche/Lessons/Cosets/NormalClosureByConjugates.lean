import Arche.Lessons.Cosets.Conjugation
import Arche.Lessons.Cosets.NormalSubgroups

set_option autoImplicit false

namespace Arche.Lessons.Cosets.NormalClosureByConjugates

open Conjugation NormalSubgroups
variable {G : Type*} [Group G] (S : Set G)

/-- grp.cosets.normal-closure, the family T. -/
def conjugates : Set G := {y | ∃ g, ∃ s ∈ S, y = conjugateElement g s}

/-- grp.cosets.normal-closure, the generated subgroup K. -/
def generated := Subgroup.closure (conjugates S)

/-- grp.cosets.normal-closure.proof-conjugate-family, step 1, use the identity. -/
lemma contains : S ⊆ conjugates S ∧ conjugates S ⊆ generated S :=
  ⟨fun s hs => ⟨1, s, hs, by rw [conjugateElement, one_mul, inv_one, mul_one]⟩,
    Subgroup.subset_closure⟩

/-- grp.cosets.normal-closure.proof-conjugate-family, step 2, translate the conjugator. -/
lemma permutes (x : G) : conjugateSubset x (conjugates S) = conjugates S := by
  have maps (a : G) {y : G} (hy : y ∈ conjugates S) : conjugateElement a y ∈ conjugates S := by
    obtain ⟨g, s, hs, rfl⟩ := hy
    exact ⟨a*g, s, hs, by unfold conjugateElement; group⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact maps x hy
  · intro y hy
    exact ⟨_, maps x⁻¹ hy, by unfold conjugateElement; group⟩

/-- grp.cosets.normal-closure.proof-conjugate-family, step 2, transport the generators. -/
lemma fixed (x : G) : conjugateSubgroupByImage x (generated S) = generated S := by
  rw [generated, conjugationOfClosureByMinimality, permutes]

/-- grp.cosets.normal-closure.proof-conjugate-family, step 2, invariance gives normality. -/
lemma normal : (generated S).Normal :=
  (normalityByCycleOfImplications _).1.mpr fun x =>
    congrArg (fun K : Subgroup G => (K : Set G)) (fixed S x)

/-- grp.cosets.normal-closure.proof-conjugate-family, step 3, contain T then K. -/
lemma minimal (N : Subgroup G) (hn : N.Normal) (hs : S ⊆ N) : generated S ≤ N := by
  have all : conjugates S ⊆ N := by
    rintro _ ⟨g, s, h, rfl⟩
    exact hn.conj_mem s (hs h) g
  exact (Subgroup.closure_le _).mpr all

/-- grp.cosets.normal-closure.proof-conjugate-family, step 3, empty family. -/
lemma empty : conjugates (∅ : Set G) = ∅ ∧ generated (∅ : Set G) = ⊥ := by
  have e : conjugates (∅ : Set G) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨_, _, h, _⟩
    exact h
  exact ⟨e, by rw [generated, e, Subgroup.closure_empty]⟩

/-- grp.cosets.normal-closure, combine containment, normality and minimality. -/
theorem closure_by_conjugates :
    generated S = Subgroup.closure {y | ∃ g, ∃ s ∈ S, y = g*s*g⁻¹} ∧
    S ⊆ generated S ∧ IsLeast {N : Subgroup G | N.Normal ∧ S ⊆ N} (generated S) := by
  have h := (contains S).1.trans (contains S).2
  exact ⟨rfl, h, ⟨normal S, h⟩, fun N hn => minimal S N hn.1 hn.2⟩

end Arche.Lessons.Cosets.NormalClosureByConjugates
