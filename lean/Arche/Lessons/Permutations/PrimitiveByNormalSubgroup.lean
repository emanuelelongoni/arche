import Mathlib
import Arche.Lessons.Permutations.TransitiveThreeCycles
import Arche.Lessons.Permutations.Conjugacy
import Arche.Lessons.Cosets.Index

namespace Arche.Lessons.Permutations.PrimitiveByNormalSubgroup

open Equiv Equiv.Perm MulAction Subgroup Conjugacy

/-- Source: grp.permutations.primitive-with-a-transposition.proof-the-cycles-generate-a-transitive-normal-subgroup. -/
theorem primitiveCycles {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : Subgroup (Perm α)) (h : IsPreprimitive G α) :
    ((∃ g ∈ G, IsSwap g) → G = ⊤) ∧
    ((∃ g ∈ G, IsThreeCycle g) → alternatingGroup α ≤ G ∧
      (G = alternatingGroup α ∨ G = ⊤)) := by
  -- normal. Work in Perm α and restrict H to G for the normality statement.
  let T (P : Perm α → Prop) := {t | t ∈ G ∧ P t}
  have normal (P : Perm α → Prop) (existsP : ∃ t ∈ G, P t)
      (nonid : ∀ t, P t → t ≠ 1) (conj : ∀ g t : Perm α, P t → P (g * t * g⁻¹)) :
      closure (T P) ≤ G ∧ ((closure (T P)).subgroupOf G).Normal ∧ closure (T P) ≠ ⊥ := by
    refine ⟨by rw [closure_le]; exact fun _ ht => ht.1, ?_, ?_⟩
    · constructor
      intro t ht g
      let f := (MulAut.conj (g : Perm α)).toMonoidHom
      have stable : f '' T P ⊆ T P := by
        rintro _ ⟨u,⟨hu,hp⟩,rfl⟩
        exact ⟨G.mul_mem (G.mul_mem g.property hu) (G.inv_mem g.property), conj g u hp⟩
      have sub : (closure (T P)).map f ≤ closure (T P) := by
        rw [MonoidHom.map_closure]
        exact closure_mono stable
      exact sub (show f t ∈ (closure (T P)).map f from ⟨t,ht,rfl⟩)
    · obtain ⟨t,ht,hp⟩ := existsP
      intro bot
      have hm : t ∈ closure (T P) := subset_closure ⟨ht,hp⟩
      rw [bot, mem_bot] at hm
      exact nonid t hp hm
  -- transitive (core). Quoted: grp.linear.normal-subgroup-orbits-in-primitive-actions.
  have transitive (H : Subgroup (Perm α)) (le : H ≤ G) (norm : (H.subgroupOf G).Normal)
      (ne : H ≠ ⊥) : IsPretransitive H α := by
    have acts : fixedPoints (H.subgroupOf G) α ≠ Set.univ := by
      intro fixes
      apply ne
      apply eq_bot_iff.mpr
      intro t ht
      apply mem_bot.mpr
      ext x
      have hx : x ∈ fixedPoints (H.subgroupOf G) α := by rw [fixes]; trivial
      exact (mem_fixedPoints.mp hx) ⟨⟨t,le ht⟩,ht⟩
    have tr := IsQuasiPreprimitive.isPretransitive_of_normal acts
    constructor
    intro x y
    obtain ⟨g,hg⟩ := tr.exists_smul_eq x y
    exact ⟨⟨g.val.val,g.property⟩,hg⟩
  -- transpositions. Quoted: grp.permutations.transposition-graph, parts 1 and 2 combined.
  have swaps (ex : ∃ g ∈ G, IsSwap g) : G = ⊤ := by
    obtain ⟨le,norm,ne⟩ := normal IsSwap ex (by
      rintro t ht rfl
      simpa using isSwap_iff_cycleType.mp ht) (by
      intro g t ht
      rw [isSwap_iff_cycleType, conjugacyRelabelPreservesType]
      exact isSwap_iff_cycleType.mp ht)
    have tr := transitive _ le norm ne
    have top := closure_of_isSwap_of_isPretransitive (S := T IsSwap) (fun _ ht => ht.2)
    exact top_unique (top ▸ le : ⊤ ≤ G)
  refine ⟨swaps, fun ex => ?_⟩
  -- three-cycles
  have contains : alternatingGroup α ≤ G := by
    obtain ⟨le,norm,ne⟩ := normal IsThreeCycle ex (fun _ ht => ht.ne_one) (by
      intro g t ht
      rw [IsThreeCycle, conjugacyRelabelPreservesType]
      exact ht)
    have tr := transitive _ le norm ne
    rw [← TransitiveThreeCycles.closure_eq_alternatingGroup (T IsThreeCycle) (fun _ ht => ht.2) tr]
    exact le
  -- an-or-sn. Quoted: grp.cosets.index-multiplicative-finite-group.
  refine ⟨contains, ?_⟩
  have tower := Arche.Lessons.Cosets.Index.towerByDividingFiniteOrders G _ contains
  rw [alternatingGroup.index_eq_two] at tower
  have divides : G.index ∣ 2 := ⟨_,tower⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp divides with one | two
  · exact Or.inr (Subgroup.index_eq_one.mp one)
  rw [two, two_mul] at tower
  have rel : (alternatingGroup α).relIndex G = 1 := by omega
  exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp rel) contains)

end Arche.Lessons.Permutations.PrimitiveByNormalSubgroup
