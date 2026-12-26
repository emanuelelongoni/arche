import Arche.Lessons.GroupSeries.ReducedTools

namespace Arche.Lessons.Astra.SeriesJordanHolder1.Trivial

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

variable {G : Type*} [Group G]

def dropAt (S : Series G) (i : Fin S.length) : Prop := tm S (i + 1) ≠ tm S i

abbrev Flats (S : Series G) := {i : Fin S.length // ¬ dropAt S i}

/-- A repeated subgroup fills the interval between its occurrences. -/
theorem block (S : Series G) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k)
    (e : tm S i = tm S k) : tm S j = tm S i :=
  le_antisymm (tm_antitone S h) (e.le.trans (tm_antitone S h'))

private theorem count (S : Series G) :
    (reduced S).length + Nat.card (Flats S) = S.length := by
  classical
  obtain ⟨e, _⟩ := exists_reduced_pos S
  let f : Fin (reduced S).length ⊕ Flats S ≃ Fin S.length :=
    (Equiv.sumCongr e.toEquiv (Equiv.refl _)).trans (Equiv.sumCompl (dropAt S))
  simpa [Nat.card_eq_fintype_card] using Fintype.card_congr f

private theorem length_eq {S T : Series G} (h : S.Equivalent T) : S.length = T.length := by
  obtain ⟨σ, _⟩ := h
  simpa using Fintype.card_congr σ

private theorem flat_count {S T : Series G} (h : (reduced S).Equivalent (reduced T))
    (hl : S.length = T.length) : Nat.card (Flats S) = Nat.card (Flats T) := by
  have := length_eq h
  have := count S
  have := count T
  omega

/-- Match the strict drops by the reduced equivalence, the repeated steps
by an arbitrary bijection, and combine the two on disjoint sums. -/
theorem extend {S T : Series G} (h : (reduced S).Equivalent (reduced T))
    (hl : S.length = T.length) : S.Equivalent T := by
  classical
  let τ := Fintype.equivOfCardEq (α := Flats S) (β := Flats T)
    (by simpa [Nat.card_eq_fintype_card] using flat_count h hl)
  obtain ⟨σ, hσ⟩ := h
  simp only [term_castSucc, term_succ] at hσ
  obtain ⟨e, he⟩ := exists_reduced_pos S
  obtain ⟨f, hf⟩ := exists_reduced_pos T
  let a : Fin (reduced S).length ⊕ Flats S ≃ Fin S.length :=
    (Equiv.sumCongr e.toEquiv (Equiv.refl _)).trans (Equiv.sumCompl (dropAt S))
  let b : Fin (reduced S).length ⊕ Flats S ≃ Fin T.length :=
    (Equiv.sumCongr (σ.trans f.toEquiv) τ).trans (Equiv.sumCompl (dropAt T))
  refine equivalent_of_param a b ?_
  rintro (k|i)
  · exact factorIso_congr (hσ k) (he k).1 (he k).2 (hf (σ k)).1 (hf (σ k)).2
  · exact factorIso_of_le (not_not.mp i.property).ge (not_not.mp (τ i).property).ge

theorem certificate {S T : Series G} (hS : S.IsSubnormal) (hT : T.IsSubnormal) :
    (∀ i : Fin S.length, Subsingleton (S.term i.castSucc ⧸
      (S.term i.succ).subgroupOf (S.term i.castSucc)) ↔ S.term i.succ = S.term i.castSucc) ∧
    (∀ i j k : ℕ, i ≤ j → j ≤ k → tm S i = tm S k → tm S j = tm S i) ∧
    (reduced S).IsSubnormal ∧ (reduced S).Strict ∧
    (∃ e : Fin (reduced S).length ≃o {i // dropAt S i}, ∀ k : Fin (reduced S).length,
      tm (reduced S) k = tm S (e k).1 ∧ tm (reduced S) (k + 1) = tm S ((e k).1 + 1)) ∧
    (reduced S).length = Nat.card {i // dropAt S i} ∧
    (reduced T).IsSubnormal ∧ (reduced T).Strict ∧
    (S.Equivalent T → (reduced S).Equivalent (reduced T) ∧
      Nat.card (Flats S) = Nat.card (Flats T)) ∧
    (S.Equivalent T ↔ S.length = T.length ∧ (reduced S).Equivalent (reduced T)) := by
  refine ⟨?_, fun _ _ _ => block S, reduced_isSubnormal hS, reduced_strict S,
    exists_reduced_pos S, ?_, reduced_isSubnormal hT, reduced_strict T,
    fun h => ⟨reduced_equivalent h, flat_count (reduced_equivalent h) (length_eq h)⟩,
    fun h => ⟨length_eq h, reduced_equivalent h⟩, fun h => extend h.2 h.1⟩
  · intro i
    rw [subsingleton_factor_iff]
    exact ⟨fun h => le_antisymm (S.step i) h, fun h => h.ge⟩
  · obtain ⟨e, _⟩ := exists_reduced_pos S
    simpa [dropAt] using Nat.card_congr e.toEquiv

end Arche.Lessons.Astra.SeriesJordanHolder1.Trivial
