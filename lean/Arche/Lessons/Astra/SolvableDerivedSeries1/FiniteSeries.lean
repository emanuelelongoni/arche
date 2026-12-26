import Arche.Lessons.GroupSeries.JordanHolder

namespace Arche.Lessons.Astra.SolvableDerivedSeries1.FiniteSeries

open Arche.Lessons.GroupSeries Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u

def PrimeOrder (Q : Type u) [Group Q] : Prop := (Nat.card Q).Prime
def AbelianFactor (Q : Type u) [Group Q] : Prop := ∀ x y : Q, x * y = y * x

lemma invariant (Q R : Type u) [Group Q] [Group R] (e : Nonempty (Q ≃* R))
    (h : PrimeOrder Q) : PrimeOrder R := by
  obtain ⟨e⟩ := e
  rwa [PrimeOrder, ← Nat.card_congr e.toEquiv]

def Cut (G : Type u) [Group G] : Prop := ∃ S : Series G, S.FactorsHave PrimeOrder

lemma carry {G H : Type u} [Group G] [Group H] (e : G ≃* H) (h : Cut G) : Cut H := by
  obtain ⟨S,hS⟩ := h
  exact ⟨transport S e,transport_factorsHave invariant hS e⟩

variable {G : Type u} [Group G] [Finite G]

lemma refine_series
    (refine_factor : ∀ (Q : Type u) [Group Q] [Finite Q], AbelianFactor Q → Cut Q)
    (S : Series G) (h : S.FactorsHave AbelianFactor) : Cut G := by
  have chain (i : ℕ) (hi : i ≤ S.length) : Cut (tm S i) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [tm_length]
      exact ⟨trivialSeries _,fun i => i.elim0⟩
    | of_succ i hi ih =>
      obtain ⟨hn,ha⟩ := factorsHave_iff.mp h i hi
      have le : tm S (i+1) ≤ tm S i := tm_antitone S i.le_succ
      obtain ⟨T,ht⟩ := carry (Subgroup.subgroupOfEquivOfLe le).symm ih
      obtain ⟨Q,hq⟩ := refine_factor (Factor (tm S i) (tm S (i+1))) ha
      exact ⟨splice Q T,splice_factorsHave invariant hq ht⟩
  have top := chain 0 (Nat.zero_le _)
  rw [tm_zero] at top
  exact carry Subgroup.topEquiv top

omit [Finite G] in
lemma simple {S : Series G} (h : S.FactorsHave PrimeOrder) : S.IsComposition := by
  intro i
  obtain ⟨hn,hp⟩ := h i
  exact ⟨hn,isSimpleGroup_of_prime_card (hp := ⟨hp⟩) rfl⟩

omit [Finite G] in
lemma abelian {S : Series G} (h : S.FactorsHave PrimeOrder) : S.FactorsHave AbelianFactor := by
  intro i
  obtain ⟨hn,hp⟩ := h i
  let Q := Factor (S.term i.castSucc) (S.term i.succ)
  let : Fact (Nat.card Q).Prime := ⟨hp⟩
  let : IsCyclic Q := isCyclic_of_prime_card (p := Nat.card Q) rfl
  exact ⟨hn,IsCyclic.commGroup.mul_comm⟩

theorem equivalence
    (refine_factor : ∀ (Q : Type u) [Group Q] [Finite Q], AbelianFactor Q → Cut Q)
    (G : Type u) [Group G] [Finite G] :
    ((∃ S : Series G, S.FactorsHave AbelianFactor) ↔
      ∃ S : Series G, S.IsComposition ∧ S.FactorsHave PrimeOrder) ∧
    ((∃ S : Series G, S.IsComposition ∧ S.FactorsHave PrimeOrder) ↔
      ∀ S : Series G, S.IsComposition → S.FactorsHave PrimeOrder) := by
  have universal : (∃ S : Series G, S.IsComposition ∧ S.FactorsHave PrimeOrder) →
      ∀ T : Series G, T.IsComposition → T.FactorsHave PrimeOrder := by
    rintro ⟨S,hs,hp⟩ T ht
    obtain ⟨σ,matchFactors⟩ := (JordanHolder.by_order S T hs ht).equivalent
    intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact factorHas_of_iso invariant (matchFactors i) (hp i)
  have back : (∀ T : Series G, T.IsComposition → T.FactorsHave PrimeOrder) →
      ∃ S : Series G, S.FactorsHave AbelianFactor := by
    intro h
    obtain ⟨S,hs⟩ := UnrefinableSeries.exists_composition_by_descent G
    exact ⟨S,abelian (h S hs)⟩
  have forward : (∃ S : Series G, S.FactorsHave AbelianFactor) →
      ∃ S : Series G, S.IsComposition ∧ S.FactorsHave PrimeOrder := by
    rintro ⟨S,h⟩
    obtain ⟨T,ht⟩ := refine_series refine_factor S h
    exact ⟨T,simple ht,ht⟩
  exact ⟨⟨forward,back ∘ universal⟩,⟨universal,forward ∘ back⟩⟩

end Arche.Lessons.Astra.SolvableDerivedSeries1.FiniteSeries
