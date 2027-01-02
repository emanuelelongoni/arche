import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Families of winning sets that respect "and" and "not". -/

namespace Arche.Lessons.Next.N8Compact.Votes

variable {I : Type*}

/-- The rules (1) and (2) for a family `D` of winning sets. -/
structure Rules (D : Set (Set I)) : Prop where
  and : ∀ A B, A ∩ B ∈ D ↔ A ∈ D ∧ B ∈ D
  not : ∀ A, Aᶜ ∈ D ↔ A ∉ D

/-- Step 1: a set that contains a winning set wins. -/
theorem larger {D : Set (Set I)} (h : Rules D) {A B : Set I} (hA : A ∈ D) (hAB : A ⊆ B) :
    B ∈ D := by
  have e : A ∩ B = A := Set.inter_eq_left.mpr hAB
  exact ((h.and A B).mp (e.symm ▸ hA)).2

/-- Step 2: the empty set does not win. -/
theorem empty_loses {D : Set (Set I)} (h : Rules D) : ∅ ∉ D := by
  intro he
  have hu : (∅ : Set I)ᶜ ∈ D := larger h he (Set.empty_subset _)
  exact (h.not ∅).mp hu he

theorem univ_wins {D : Set (Set I)} (h : Rules D) : Set.univ ∈ D := by
  have := (h.not ∅).mpr (empty_loses h)
  rwa [Set.compl_empty] at this

/-- Step 2: the family is an ultrafilter. -/
def toUltrafilter {D : Set (Set I)} (h : Rules D) : Ultrafilter I :=
  Ultrafilter.ofComplNotMemIff
    { sets := D
      univ_sets := univ_wins h
      sets_of_superset := larger h
      inter_sets := fun hA hB => (h.and _ _).mpr ⟨hA, hB⟩ }
    (fun A => by
      change Aᶜ ∉ D ↔ A ∈ D
      rw [h.not A, not_not])

/-- Step 3: an ultrafilter satisfies the rules. -/
theorem rules_of_ultrafilter (U : Ultrafilter I) : Rules {A | A ∈ U} where
  and A B := by
    constructor
    · intro h
      exact ⟨Filter.mem_of_superset h Set.inter_subset_left,
        Filter.mem_of_superset h Set.inter_subset_right⟩
    · exact fun h => Filter.inter_mem h.1 h.2
  not A := by
    constructor
    · intro hc hA
      have : A ∩ Aᶜ ∈ U := Filter.inter_mem hA hc
      rw [Set.inter_compl_self] at this
      exact U.empty_notMem this
    · intro hA
      exact (U.mem_or_compl_mem A).resolve_left hA

/-- Step 4, by (1) alone: the intersection of finitely many winning sets wins. -/
theorem finite_inter {D : Set (Set I)} (h : Rules D) {S : Set (Set I)} (hf : S.Finite)
    (hS : S ⊆ D) : ⋂₀ S ∈ D := by
  induction S, hf using Set.Finite.induction_on with
  | empty => rw [Set.sInter_empty]; exact univ_wins h
  | @insert A S _ _ ih =>
    rw [Set.sInter_insert]
    exact (h.and _ _).mpr ⟨hS (Set.mem_insert _ _), ih fun B hB => hS (Set.mem_insert_of_mem _ hB)⟩

/-- Step 4: with finitely many voters there is a dictator. -/
theorem dictator [Finite I] {D : Set (Set I)} (h : Rules D) : ∃ d, ∀ A, A ∈ D ↔ d ∈ A := by
  have hw : ⋂₀ D ∈ D := finite_inter h D.toFinite subset_rfl
  obtain ⟨d, hd⟩ : (⋂₀ D).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro e
    exact empty_loses h (e ▸ hw)
  refine ⟨d, fun A => ⟨fun hA => hd A hA, fun hdA => ?_⟩⟩
  have : Aᶜ ∉ D := fun hc => hd _ hc hdA
  by_contra hA
  exact this ((h.not A).mpr hA)

/-- `logic.compact.votes.proof`. (a) A family satisfies (1) and (2) if and only if it is the family
of sets of an ultrafilter. (b) If there are finitely many voters, it consists of all sets that
contain one voter. The remarks: "and" and "not" of sentences, and the majority of three voters
violates (1). -/
theorem votes :
    (∀ (I : Type*) [Nonempty I] (D : Set (Set I)),
      (Rules D → ∃ U : Ultrafilter I, ∀ A, A ∈ U ↔ A ∈ D) ∧
      (∀ U : Ultrafilter I, Rules {A | A ∈ U}) ∧
      (Finite I → Rules D → ∃ d : I, D = {A | d ∈ A}) ∧
      (Rules D → ∀ φ ψ : I → Prop,
        ({i | φ i ∧ ψ i} ∈ D ↔ {i | φ i} ∈ D ∧ {i | ψ i} ∈ D) ∧
        ({i | ¬ φ i} ∈ D ↔ {i | φ i} ∉ D))) ∧
    ¬ ∀ A B : Set (Fin 3), A ∩ B ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} ↔
      A ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} ∧ B ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} := by
  refine ⟨fun I _ D => ⟨fun h => ⟨toUltrafilter h, fun A => Iff.rfl⟩, rules_of_ultrafilter,
    fun _ h => ?_, fun h φ ψ => ⟨h.and _ _, h.not _⟩⟩, fun h => ?_⟩
  · obtain ⟨d, hd⟩ := dictator h
    exact ⟨d, Set.ext hd⟩
  · have key := (h {0, 1} {1, 2}).mpr
      ⟨(Set.ncard_pair (by decide)).ge, (Set.ncard_pair (by decide)).ge⟩
    have e : ({0, 1} ∩ {1, 2} : Set (Fin 3)) = {1} := by
      ext i; fin_cases i <;> simp
    rw [e] at key
    simp at key

end Arche.Lessons.Next.N8Compact.Votes
