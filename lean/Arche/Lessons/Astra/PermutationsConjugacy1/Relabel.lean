import Arche.Lessons.Permutations.Conjugacy


namespace Arche.Lessons.Astra.PermutationsConjugacy1.Relabel

open Equiv Equiv.Perm Arche.Lessons.Permutations.Conjugacy
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem chase (s p : Perm X) :
    (∀ l : List X, l.Nodup → (l.map s).Nodup ∧ (l.map s).length = l.length ∧
      s * l.formPerm * s⁻¹ = (l.map s).formPerm) ∧
    (∀ rows : List (List X), (∀ l ∈ rows, l.Nodup) →
      s * (rows.map List.formPerm).prod * s⁻¹ =
        (rows.map (fun l => (l.map s).formPerm)).prod) ∧
    (∀ cs : List (Perm X), cs.prod = p → (∀ c ∈ cs, c.IsCycle) →
      cs.Pairwise Perm.Disjoint →
      let ds := cs.map (fun c => s * c * s⁻¹)
      ds.prod = s * p * s⁻¹ ∧ (∀ c ∈ ds, c.IsCycle) ∧ ds.Pairwise Perm.Disjoint) ∧
    (s * p * s⁻¹).cycleType = p.cycleType ∧
    (s * p * s⁻¹).partition.parts = p.partition.parts := by
  have ty := conjugacyRelabelPreservesType s p
  refine ⟨fun l hl => ⟨hl.map s.injective, List.length_map _,
    conjugacyRelabelWordByFollowingEntries s l hl⟩,
    conjugacyRelabelWholeWord s, ?_, ty, ?_⟩
  · intro cs h hc hd ds
    refine ⟨?_, ?_, ?_⟩
    · rw [← h]
      exact List.prod_hom cs (MulAut.conj s).toMonoidHom
    · intro c hmem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
      exact (hc z hz).conj
    · exact List.pairwise_map.mpr (hd.imp fun {a b} => conjugacyRelabelKeepsDisjointness s a b)
  · rw [Perm.parts_partition, Perm.parts_partition, ty, conjugacyRelabelSupportImage, Finset.card_map]

theorem align (p q : Perm X) :
    (IsConj p q ↔ p.cycleType = q.cycleType) ∧
    (∀ (a b : List (List X)), a.flatten.Nodup → b.flatten.Nodup →
      (∀ x, x ∈ a.flatten) → (∀ x, x ∈ b.flatten) →
      a.map List.length = b.map List.length →
      (a.map List.formPerm).prod = p → (b.map List.formPerm).prod = q →
      (∃ s : Perm X, a.map (List.map s) = b) ∧
      ∀ s : Perm X, a.map (List.map s) = b → s * p * s⁻¹ = q) ∧
    (∀ s : Perm X, s * p * s⁻¹ = q → ∀ t : Perm X,
      t * p * t⁻¹ = q ↔ ∃ z : Subgroup.centralizer ({p} : Set (Perm X)), t = s * z) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun s hs t => conjugacyAllConjugatorsCoset p q s t hs⟩
  · intro h
    obtain ⟨s, rfl⟩ := isConj_iff.mp h
    exact (conjugacyRelabelPreservesType s p).symm
  · intro he
    obtain ⟨_, _, s, _, _, _, _, hs⟩ := conjugacySameTypeBySlotAlignment p q he
    exact isConj_iff.mpr ⟨s, hs⟩
  · intro a b na nb ca cb lengths pa pb
    have nd := (List.nodup_flatten.mp na).1
    obtain ⟨s, hs, _⟩ := conjugacyByAligningWrittenRows a b na nb ca cb lengths nd
    refine ⟨⟨s, hs⟩, ?_⟩
    intro t ht
    rw [← pa, ← pb, conjugacyRelabelWholeWord t a nd, ← ht, List.map_map]
    rfl

end Arche.Lessons.Astra.PermutationsConjugacy1.Relabel
