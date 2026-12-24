import Mathlib
import Arche.Lessons.Permutations.TransitiveThreeCycles
import Arche.Lessons.Permutations.Conjugacy

namespace Arche.Lessons.Permutations.PrimitiveByRelation

open Equiv Equiv.Perm MulAction Subgroup Conjugacy
open scoped Pointwise

/-- Source: grp.permutations.primitive-with-a-transposition.proof-invariant-equivalence-relation. -/
theorem primitiveCycles {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : Subgroup (Perm α)) (h : IsPreprimitive G α) :
    ((∃ g ∈ G, IsSwap g) → G = ⊤) ∧
    ((∃ g ∈ G, IsThreeCycle g) → alternatingGroup α ≤ G ∧
      (G = alternatingGroup α ∨ G = ⊤)) := by
  -- classes-are-a-partition. Quoted: grp.linear.primitive-actions-and-blocks.
  have classes (R : α → α → Prop) (eq : Equivalence R)
      (stable : ∀ g ∈ G, ∀ i j, R i j → R (g i) (g j))
      {a b : α} (ab : a ≠ b) (rel : R a b) : ∀ i j, R i j := by
    let C (i : α) := {j | R i j}
    have image (g : G) (i : α) : g • C i = C (g.val i) := by
      ext j
      constructor
      · rintro ⟨k,hk,rfl⟩
        exact stable g g.property i k hk
      · intro hj
        refine ⟨g.val⁻¹ j, ?_, show g.val (g.val⁻¹ j) = j by simp⟩
        simpa [C] using stable g.val⁻¹ (G.inv_mem g.property) (g.val i) j hj
    have block (i : α) : IsBlock G (C i) := by
      intro g k diff
      rw [image, image] at diff ⊢
      apply Set.disjoint_left.mpr
      intro j gj kj
      have link := eq.trans (show R (g.val i) j from gj) (eq.symm kj)
      apply diff
      ext x
      exact ⟨fun hx => eq.trans (eq.symm link) hx, fun hx => eq.trans link hx⟩
    have all : C a = Set.univ :=
      (h.isTrivialBlock_of_isBlock (block a)).resolve_left fun sub => ab (sub (eq.refl a) rel)
    have ra (x : α) : R a x := show x ∈ C a by rw [all]; trivial
    exact fun i j => eq.trans (eq.symm (ra i)) (ra j)
  -- transposition-relation
  let R (i j : α) := i = j ∨ swap i j ∈ G
  have relabel (g : Perm α) (hg : g ∈ G) {i j : α} (hs : swap i j ∈ G) :
      swap (g i) (g j) ∈ G := by
    have m := G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg)
    rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right] at m
  have swaps : Equivalence R ∧ (∀ g ∈ G, ∀ i j, R i j → R (g i) (g j)) := by
    refine ⟨⟨fun _ => .inl rfl, ?_, ?_⟩, ?_⟩
    · rintro i j (e | m)
      · exact .inl e.symm
      · exact .inr (by rwa [swap_comm])
    · intro i j k ij jk
      by_cases a : i = j
      · subst j; exact jk
      by_cases b : j = k
      · subst k; exact ij
      by_cases c : i = k
      · exact .inl c
      have m := relabel _ (jk.resolve_left b) (ij.resolve_left a)
      rw [swap_apply_of_ne_of_ne a c, swap_apply_left] at m
      exact .inr m
    · rintro g hg i j (e | m)
      · exact .inl (congrArg g e)
      · exact .inr (relabel g hg m)
  -- all-transpositions. Quoted: grp.permutations.generators-of-sn (i).
  have partOne : (∃ g ∈ G, IsSwap g) → G = ⊤ := by
    rintro ⟨g,hg,a,b,ab,rfl⟩
    have all := classes R swaps.1 swaps.2 ab (.inr hg)
    apply top_unique
    rw [← closure_isSwap, closure_le]
    rintro t ⟨i,j,ij,rfl⟩
    exact (all i j).resolve_left ij
  -- three-cycle-relation (core)
  let Q (i j : α) := i = j ∨ ∃ s ∈ G, IsThreeCycle s ∧ s i ≠ i ∧ s j ≠ j
  have direction {s : Perm α} (hs : s.IsThreeCycle) {i j : α}
      (ij : i ≠ j) (si : s i ≠ i) (sj : s j ≠ j) : s i = j ∨ s⁻¹ i = j := by
    have hj := mem_supportFinset_iff.mpr sj
    rw [hs.support_eq_iff_mem_support.mpr (mem_supportFinset_iff.mpr si)] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with e | e | e
    · exact (ij e.symm).elim
    · exact .inl e.symm
    right
    have cube : s (s (s i)) = i := by
      change (s * (s * s)) i = i
      rw [← mul_assoc, ← pow_two, ← pow_succ, show 2 + 1 = (3 : ℕ) by rfl, ← hs.orderOf, pow_orderOf_eq_one, Perm.one_apply]
    rw [e, ← s.injective.eq_iff, show s (s⁻¹ i) = i by simp, cube]
  have move (g : Perm α) (hg : g ∈ G) {t : Perm α} (ht : t ∈ G) (tc : t.IsThreeCycle)
      {i j : α} (ti : t i ≠ i) (tj : t j ≠ j) : Q (g i) (g j) := by
    refine .inr ⟨g * t * g⁻¹,G.mul_mem (G.mul_mem hg ht) (G.inv_mem hg), ?_,
      (conjugacyRelabelPointMoves g t i).mpr ti, (conjugacyRelabelPointMoves g t j).mpr tj⟩
    rw [IsThreeCycle, conjugacyRelabelPreservesType]
    exact tc
  have triples : Equivalence Q ∧ (∀ g ∈ G, ∀ i j, Q i j → Q (g i) (g j)) := by
    refine ⟨⟨fun _ => .inl rfl, ?_, ?_⟩, ?_⟩
    · rintro i j (e | ⟨s,m,c,u,v⟩)
      · exact .inl e.symm
      · exact .inr ⟨s,m,c,v,u⟩
    · intro i j k ij jk
      by_cases a : i = j
      · subst j; exact jk
      by_cases b : j = k
      · subst k; exact ij
      by_cases c : i = k
      · exact .inl c
      obtain ⟨s,hs,sc,si,sj⟩ := ij.resolve_left a
      obtain ⟨t,ht,tc,tj,tk⟩ := jk.resolve_left b
      by_cases sk : s k = k
      · obtain ⟨r,hr,rj,rk⟩ : ∃ r ∈ G, r j = i ∧ r k = k := by
          rcases direction sc (Ne.symm a) sj si with e | e
          · exact ⟨s,hs,e,sk⟩
          · exact ⟨s⁻¹,G.inv_mem hs,e,by apply s.injective; simp [sk]⟩
        have m := move r hr ht tc tj tk
        rwa [rj,rk] at m
      exact .inr ⟨s,hs,sc,si,sk⟩
    · rintro g hg i j (e | ⟨s,m,c,u,v⟩)
      · exact .inl (congrArg g e)
      · exact move g hg m c u v
  refine ⟨partOne, ?_⟩
  rintro ⟨u,hu,uc⟩
  -- common-three-cycles
  have common : ∀ i j, Q i j := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < u.supportFinset.card by rw [uc.card_support]; decide)
    have same (b : α) (hb : b ∈ u.supportFinset) : Q a b :=
      .inr ⟨u,hu,uc,mem_supportFinset_iff.mp ha,mem_supportFinset_iff.mp hb⟩
    exact classes Q triples.1 triples.2 (mem_supportFinset_iff.mp ha).symm (same _ (apply_mem_supportFinset.mpr ha))
  -- contains-an
  have contains : alternatingGroup α ≤ G := by
    let T := {s : Perm α | s ∈ G ∧ s.IsThreeCycle}
    have le : closure T ≤ G := by rw [closure_le]; exact fun _ ht => ht.1
    have tr : IsPretransitive (closure T) α := by
      constructor
      intro i j
      by_cases ij : i = j
      · exact ⟨1,by rw [one_smul]; exact ij⟩
      obtain ⟨s,hs,sc,si,sj⟩ := (common i j).resolve_left ij
      have m : s ∈ closure T := subset_closure ⟨hs,sc⟩
      rcases direction sc ij si sj with e | e
      · exact ⟨⟨s,m⟩,e⟩
      · exact ⟨⟨s⁻¹,(closure T).inv_mem m⟩,e⟩
    rwa [TransitiveThreeCycles.closure_eq_alternatingGroup T (fun _ ht => ht.2) tr] at le
  -- an-or-sn
  refine ⟨contains, ?_⟩
  by_cases eq : G = alternatingGroup α
  · exact .inl eq
  right
  obtain ⟨τ,hτ,odd⟩ := Set.not_subset.mp (show ¬ (G : Set (Perm α)) ⊆ alternatingGroup α from
    fun le => eq (le_antisymm le contains))
  have neg := (Int.units_eq_one_or (sign τ)).resolve_left (fun e => odd (Perm.mem_alternatingGroup.mpr e))
  apply top_unique
  intro σ _
  rcases Int.units_eq_one_or (sign σ) with even | oddσ
  · exact contains (Perm.mem_alternatingGroup.mpr even)
  have pair : σ * τ⁻¹ ∈ alternatingGroup α := by
    rw [Perm.mem_alternatingGroup, map_mul, map_inv, oddσ, neg]
    simp
  simpa using G.mul_mem (contains pair) hτ

end Arche.Lessons.Permutations.PrimitiveByRelation
