import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Bases as minimal spanning sets and as maximal independent sets, for every subset of every
vector space. A basis is here, as in `grp.linear.vector-space-basis`, an independent subset that
spans. Independence is read on finitely supported coefficients. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.ExtremalBases

open Submodule Set

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The relation of step 1 in both proofs: if `v` lies outside `A` and is a combination of
vectors of `A`, then no set that contains `A` and `v` is independent. -/
theorem relation {A B : Set V} {v : V} (hAB : A ⊆ B) (hvB : v ∈ B) (hvA : v ∉ A)
    (hv : v ∈ span K A) : ¬ LinearIndepOn K id B := by
  classical
  intro indep
  -- v is a finite combination c of members of A.
  obtain ⟨c, hc, sum⟩ := Submodule.mem_span_set.mp hv
  -- The relation is 1 · v - c = 0.
  let l : V →₀ K := Finsupp.single v 1 - c
  have inside : l ∈ Finsupp.supported K K B :=
    Submodule.sub_mem _ (Finsupp.single_mem_supported K 1 hvB) (fun x hx => hAB (hc hx))
  have zero : Finsupp.linearCombination K id l = 0 := by
    have total : Finsupp.linearCombination K id c = v := sum
    rw [map_sub, Finsupp.linearCombination_single, total, one_smul]
    exact sub_self v
  -- v does not occur in c, so its coefficient is 1.
  have coefficient : l v = 1 := by
    have absent : c v = 0 := Finsupp.notMem_support_iff.mp fun h => hvA (hc h)
    simp [l, absent]
  rw [linearIndepOn_iff.mp indep l inside zero] at coefficient
  exact zero_ne_one coefficient

/-- Step 1 for minimal spanning sets. -/
theorem basisMinimal {S T : Set V} (indep : LinearIndepOn K id S) (proper : T ⊂ S) :
    span K T ≠ ⊤ := by
  intro spans
  obtain ⟨s, hs, hsT⟩ := exists_of_ssubset proper
  exact relation proper.subset hs hsT (spans ▸ mem_top) indep

/-- Step 2 for minimal spanning sets: solve a nontrivial relation for one vector. -/
theorem redundant {S : Set V} (spans : span K S = ⊤) (dep : ¬ LinearIndepOn K id S) :
    ∃ s ∈ S, span K (S \ {s}) = ⊤ := by
  classical
  rw [linearIndepOn_iff] at dep
  push Not at dep
  obtain ⟨l, inside, zero, nontrivial⟩ := dep
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp nontrivial
  have hs : l s ≠ 0 := hs
  have hsS : s ∈ S := inside (Finsupp.mem_support_iff.mpr hs)
  -- Separate the term of s from the others.
  have split : l s • s + ∑ t ∈ l.support.erase s, l t • t = 0 := by
    rw [Finset.add_sum_erase _ (fun t => l t • t) (Finsupp.mem_support_iff.mpr hs)]
    exact zero
  -- Divide by the coefficient of s.
  have solve : s = -(l s)⁻¹ • ∑ t ∈ l.support.erase s, l t • t := by
    have e : l s • s = -∑ t ∈ l.support.erase s, l t • t := eq_neg_of_add_eq_zero_left split
    calc s = (l s)⁻¹ • (l s • s) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = -(l s)⁻¹ • ∑ t ∈ l.support.erase s, l t • t := by rw [e, smul_neg, neg_smul]
  have member : s ∈ span K (S \ {s}) := by
    have others : ∑ t ∈ l.support.erase s, l t • t ∈ span K (S \ {s}) :=
      sum_mem fun t ht => smul_mem _ _ (subset_span
        ⟨inside (Finset.mem_of_mem_erase ht), Finset.ne_of_mem_erase ht⟩)
    have multiple := smul_mem _ (-(l s)⁻¹) others
    rwa [← solve] at multiple
  -- The span of T contains S, hence the span of S.
  have cover : S ⊆ span K (S \ {s}) := by
    intro t ht
    by_cases e : t = s
    · exact e ▸ member
    · exact subset_span ⟨ht, e⟩
  exact ⟨s, hsS, top_unique (spans ▸ span_le.mpr cover)⟩

/-- The two subsets of a zero space. -/
theorem zeroSubsets [Subsingleton V] (S : Set V) : S = ∅ ∨ S = {0} := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · right
    ext y
    rw [Subsingleton.elim y x]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => hx⟩

/-- `lin.coords.minimal.proof`, with the zero space as the second clause. -/
theorem minimal (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ S : Set V, (LinearIndepOn K id S ∧ span K S = ⊤) ↔
      (span K S = ⊤ ∧ ∀ T : Set V, T ⊂ S → span K T ≠ ⊤)) ∧
    (Subsingleton V →
      (∀ S : Set V, (span K S = ⊤ ∧ ∀ T : Set V, T ⊂ S → span K T ≠ ⊤) ↔ S = ∅) ∧
      span K ({0} : Set V) = ⊤ ∧ (∅ : Set V) ⊂ {0} ∧ span K (∅ : Set V) = ⊤) := by
  refine ⟨fun S => ⟨fun h => ⟨h.2, fun T proper => basisMinimal h.1 proper⟩, ?_⟩, ?_⟩
  · -- Step 3.
    rintro ⟨spans, least⟩
    refine ⟨?_, spans⟩
    by_contra dep
    obtain ⟨s, hs, smaller⟩ := redundant spans dep
    exact least (S \ {s}) ⟨sdiff_subset, fun h => (h hs).2 rfl⟩ smaller
  · -- Step 4.
    intro zero
    have all (S : Set V) : span K S = ⊤ :=
      top_unique fun x _ => Subsingleton.elim 0 x ▸ zero_mem _
    have proper : (∅ : Set V) ⊂ {0} :=
      ⟨empty_subset _, fun h => h (mem_singleton (0 : V))⟩
    refine ⟨fun S => ⟨?_, ?_⟩, all _, proper, all _⟩
    · rintro ⟨_, least⟩
      rcases zeroSubsets S with h | h
      · exact h
      · exact absurd (all ∅) (least ∅ (h ▸ proper))
    · rintro rfl
      exact ⟨all ∅, fun T hT => absurd (subset_empty_iff.mp hT.subset) hT.ne⟩

/-- Step 1 for maximal independent sets. -/
theorem basisMaximal {S T : Set V} (spans : span K S = ⊤) (proper : S ⊂ T) :
    ¬ LinearIndepOn K id T := by
  obtain ⟨t, ht, htS⟩ := exists_of_ssubset proper
  exact relation proper.subset ht htS (spans ▸ mem_top)

/-- Step 2 for maximal independent sets. `LinearIndepOn.id_insert` is the cited atom
`lin.coords.adjoin`. -/
theorem enlarge {S : Set V} (indep : LinearIndepOn K id S) (gap : span K S ≠ ⊤) :
    ∃ v ∉ span K S, S ⊂ insert v S ∧ LinearIndepOn K id (insert v S) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ span K S := by
    by_contra h
    push Not at h
    exact gap (eq_top_iff'.mpr h)
  exact ⟨v, hv, ssubset_insert fun h => hv (subset_span h), indep.id_insert hv⟩

/-- `lin.coords.maximal.proof`, with the zero space as the second clause. -/
theorem maximal (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ S : Set V, (LinearIndepOn K id S ∧ span K S = ⊤) ↔
      (LinearIndepOn K id S ∧ ∀ T : Set V, S ⊂ T → ¬ LinearIndepOn K id T)) ∧
    (Subsingleton V →
      (∀ S : Set V, LinearIndepOn K id S ↔ S = ∅) ∧
      (∀ S : Set V, (LinearIndepOn K id S ∧ ∀ T : Set V, S ⊂ T → ¬ LinearIndepOn K id T) ↔
        S = ∅)) := by
  refine ⟨fun S => ⟨fun h => ⟨h.1, fun T proper => basisMaximal h.2 proper⟩, ?_⟩, ?_⟩
  · -- Step 3.
    rintro ⟨indep, greatest⟩
    refine ⟨indep, ?_⟩
    by_contra gap
    obtain ⟨v, _, larger, still⟩ := enlarge indep gap
    exact greatest _ larger still
  · -- Step 4.
    intro zero
    have empty : LinearIndepOn K id (∅ : Set V) := by
      rw [linearIndepOn_iff]
      intro l inside _
      ext x
      exact Finsupp.notMem_support_iff.mp fun h => inside h
    have single : ¬ LinearIndepOn K id ({0} : Set V) := by
      intro indep
      -- The relation 1 · 0 = 0.
      have none := linearIndepOn_iff.mp indep (Finsupp.single 0 1)
        (Finsupp.single_mem_supported K 1 (mem_singleton 0))
        (by rw [Finsupp.linearCombination_single]; exact smul_zero 1)
      have value := DFunLike.congr_fun none (0 : V)
      rw [Finsupp.single_eq_same] at value
      exact one_ne_zero value
    have only (S : Set V) : LinearIndepOn K id S ↔ S = ∅ := by
      constructor
      · intro indep
        rcases zeroSubsets S with h | h
        · exact h
        · exact absurd (h ▸ indep) single
      · rintro rfl
        exact empty
    refine ⟨only, fun S => ⟨fun h => (only S).mp h.1, ?_⟩⟩
    rintro rfl
    exact ⟨empty, fun T proper indep => proper.ne ((only T).mp indep).symm⟩

end Arche.Lessons.Linear.ExtremalBases
