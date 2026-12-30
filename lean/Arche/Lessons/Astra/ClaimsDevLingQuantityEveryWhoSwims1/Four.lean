import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Four

variable {E : Type*} [DecidableEq E]

def Conservative (Q : Finset E → Finset E → Prop) : Prop :=
  ∀ A B, Q A B ↔ Q A (A ∩ B)

/-- The comparison by cardinality is conservative precisely on universes
with at most one element. -/
lemma more [Fintype E] :
    Conservative (fun A B : Finset E => B.card < A.card) ↔ Fintype.card E ≤ 1 := by
  constructor
  · intro h
    by_contra! hgt
    have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp hgt
    obtain ⟨d,e,hde⟩ := exists_pair_ne E
    have he : ({d} : Finset E) ∩ {e} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      exact fun hx => hde (hx.1.symm.trans hx.2)
    simpa [he] using h {d} {e}
  · intro h A B
    have hs := Fintype.card_le_one_iff_subsingleton.mp h
    rcases A.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    · have hba : B ⊆ A := fun b _ => (hs.elim a b) ▸ ha
      rw [Finset.inter_eq_right.mpr hba]

theorem four (E : Type*) [Fintype E] [DecidableEq E] :
    Conservative (fun A B : Finset E => (A \ B).card = 1) ∧
    (Conservative (fun A B : Finset E => B.card < A.card) ↔ Fintype.card E ≤ 1) ∧
    Conservative (fun A B : Finset E => A.card ≤ 3 * (A ∩ B).card) ∧
    (Nonempty E → ¬ Conservative (fun A B : Finset E => ∃ x ∈ B, x ∉ A)) ∧
    (∀ A B : Finset E, (∃ x ∈ B, x ∉ A) ↔ ¬ B ⊆ A) ∧
    (∀ Q : Finset E → Finset E → Prop,
      Conservative Q ↔ Conservative (fun A B => ¬ Q A B)) := by
  refine ⟨?_, more, ?_, ?_, ?_, ?_⟩
  · intro A B
    have eq : A \ (A ∩ B) = A \ B := by ext x; simp
    simp only [eq]
  · intro A B
    simp only [← Finset.inter_assoc, Finset.inter_self]
  · rintro ⟨a⟩ h
    have bad := (h ∅ Finset.univ).mp ⟨a, Finset.mem_univ _, Finset.notMem_empty _⟩
    simp at bad
  · intro A B
    exact Finset.not_subset.symm
  · intro Q
    exact ⟨fun h A B => not_congr (h A B), fun h A B => by simpa using not_congr (h A B)⟩

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Four
