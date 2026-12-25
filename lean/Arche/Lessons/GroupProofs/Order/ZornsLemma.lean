import Arche.Lessons.GroupProofs.Order.ChoiceEquivalents
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic

/-!
# Zorn's lemma, its form for families of sets, Tukey's lemma and the well-ordering theorem

The arguments are the implications proved in `ChoiceEquivalents`, started from the axiom of choice:
choice gives Hausdorff's principle by the fixed-point theorem of Bourbaki and Witt, an upper bound
of a maximal chain is a maximal element, and the remaining theorems follow from Zorn's lemma.
Mathlib's own Zorn's lemma is not used.
-/

namespace Arche.Lessons.GroupProofs.Order.ZornsLemma

open Arche.Lessons.GroupProofs.Order.ChoiceEquivalents

universe u

/-- The axiom of choice, which is an axiom of the ambient logic. -/
theorem choice : AC.{u} := by
  intro I X S hS
  choose c hc using hS
  exact ⟨{a | a.2 = c a.1}, fun i => ⟨c i, rfl, hc i, fun y hy => hy⟩⟩

/-- Hausdorff's maximality principle, by the fixed-point theorem. -/
theorem hausdorff : H.{u} := hausdorff_of_choice Classical.em choice

/-- The remarks in the statement of Zorn's lemma: the form of the hypothesis that admits the empty
chain, and the two examples showing that neither hypothesis can be dropped. -/
def Remarks : Prop :=
  (∀ (P : Type u) [PartialOrder P],
    (∀ C : Set P, C = ∅ ∨ Chain C → ∃ b, ∀ x ∈ C, x ≤ b) ↔
      Nonempty P ∧ ∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) ∧
  ((∀ C : Set Empty, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) ∧ ¬ ∃ m : Empty, ∀ x, m ≤ x → x = m) ∧
  (Nonempty ℤ ∧ (¬ ∃ m : ℤ, ∀ x, m ≤ x → x = m) ∧ Chain (Set.univ : Set ℤ) ∧
    ¬ ∃ b : ℤ, ∀ x ∈ (Set.univ : Set ℤ), x ≤ b)

theorem remarks : Remarks.{u} := by
  refine ⟨fun P _ => ⟨fun h => ?_, ?_⟩, ⟨?_, fun ⟨m, _⟩ => m.elim⟩, ⟨0⟩, ?_, ?_, ?_⟩
  · obtain ⟨b, -⟩ := h ∅ (Or.inl rfl)
    exact ⟨⟨b⟩, fun C hC => h C (Or.inr hC)⟩
  · rintro ⟨⟨p⟩, h⟩ C (rfl | hC)
    · exact ⟨p, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · exact h C hC
  · rintro C ⟨⟨x, -⟩, -⟩
    exact x.elim
  · rintro ⟨m, hm⟩
    have := hm (m + 1) (by omega)
    omega
  · exact ⟨⟨0, trivial⟩, fun x _ y _ => le_total x y⟩
  · rintro ⟨b, hb⟩
    have := hb (b + 1) trivial
    omega

/-- Atom `grp.order.zorn.proof-bound-of-a-maximal-chain`. Hausdorff's principle puts `p` in a
maximal chain; an upper bound of that chain is maximal, as an element above it could be added to the
chain. The conjuncts are Zorn's lemma, the strong form given at the end of the proof, and the
remarks in the statement. -/
theorem zorn_by_maximal_chain :
    (∀ (P : Type u) [PartialOrder P], Nonempty P →
      (∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) → ∃ m : P, ∀ x, m ≤ x → x = m) ∧
    (∀ (P : Type u) [PartialOrder P], (∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) →
      ∀ p : P, ∃ m, p ≤ m ∧ ∀ x, m ≤ x → x = m) ∧
    Remarks.{u} := by
  have strong : ∀ (P : Type u) [PartialOrder P], (∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) →
      ∀ p : P, ∃ m, p ≤ m ∧ ∀ x, m ≤ x → x = m :=
    fun P _ hb p => maximal_above_of_hausdorff (hausdorff P) hb p
  refine ⟨fun P _ hP hb => ?_, strong, remarks⟩
  obtain ⟨p⟩ := hP
  obtain ⟨m, -, hm⟩ := strong P hb p
  exact ⟨m, hm⟩

/-- Zorn's lemma, in the form used below. -/
theorem zorn : Z.{u} := fun P _ hP hb => zorn_by_maximal_chain.1 P ⟨hP.choose⟩ hb

/-- Atom `grp.order.zorn-for-set-families.proof-union-is-the-upper-bound`. Zorn's lemma is applied to
the members of `𝓕` that contain `A`: the union of a chain of them lies in `𝓕`, contains `A` and is an
upper bound. A maximal element there is maximal in `𝓕`. -/
theorem zorn_for_families {S : Type u} (𝓕 : Set (Set S)) (hne : 𝓕.Nonempty)
    (h𝓕 : ClosedUnderChainUnions 𝓕) :
    (∀ A ∈ 𝓕, ∃ M ∈ 𝓕, A ⊆ M ∧ ¬ ∃ B ∈ 𝓕, M ⊂ B) ∧ ∃ M ∈ 𝓕, ¬ ∃ B ∈ 𝓕, M ⊂ B := by
  have h : ∀ A ∈ 𝓕, ∃ M ∈ 𝓕, A ⊆ M ∧ ¬ ∃ B ∈ 𝓕, M ⊂ B := by
    intro A hA
    obtain ⟨M, ⟨hM, hmax⟩, hAM⟩ := families_of_zorn zorn 𝓕 h𝓕 A hA
    refine ⟨M, hM, hAM, ?_⟩
    rintro ⟨B, hB, hMB⟩
    exact hMB.ne (hmax B hB hMB.subset).symm
  obtain ⟨A, hA⟩ := hne
  obtain ⟨M, hM, -, hmax⟩ := h A hA
  exact ⟨h, M, hM, hmax⟩

/-- The finite subsets are those listed by a list. -/
theorem finiteSet_iff {X : Type*} (F : Set X) : FiniteSet F ↔ F.Finite := by
  constructor
  · rintro ⟨l, hl⟩
    exact (List.finite_toSet l).subset fun x hx => (hl x).mp hx
  · intro h
    exact ⟨h.toFinset.toList, fun x => by simp⟩

/-- Atom `grp.order.tukey-finite-character.proof-finite-subsets-sit-in-one-member`. A finite subset of
the union of a chain lies in one member of the chain, so finite character puts the union in `𝓕`, and
Zorn's lemma for families of sets applies. -/
theorem tukey {X : Type u} (𝓕 : Set (Set X)) (hne : 𝓕.Nonempty)
    (h𝓕 : FiniteCharacter Set.Finite 𝓕) :
    (∀ A ∈ 𝓕, ∃ M ∈ 𝓕, A ⊆ M ∧ ¬ ∃ B ∈ 𝓕, M ⊂ B) ∧ ∃ M ∈ 𝓕, ¬ ∃ B ∈ 𝓕, M ⊂ B := by
  refine zorn_for_families 𝓕 hne (closed_of_finiteCharacter fun S => ?_)
  rw [h𝓕 S]
  exact forall_congr' fun F => by rw [finiteSet_iff]

/-- Atom `grp.order.well-ordering-theorem.proof-zorn-on-well-ordered-subsets`. Zorn's lemma is applied
to the pairs of a subset of `X` and a well-ordering of it, where a larger pair continues a smaller one
at the top; a missing point could be put on top of a maximal pair. -/
theorem well_ordering_by_zorn (X : Type u) : ∃ r : X → X → Prop, WellOrdering r :=
  wellOrdering_of_zorn Classical.em zorn X

end Arche.Lessons.GroupProofs.Order.ZornsLemma
