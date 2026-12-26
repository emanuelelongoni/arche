import Arche.Lessons.GroupSeries.JordanHolder
import Arche.Lessons.GroupSeries.RefineToComposition

namespace Arche.Lessons.Astra.SeriesJordanHolder1.Length
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.JordanHolder
open Arche.Lessons.GroupSeries.UnrefinableSeries
universe u
variable {G A B : Type u} [Group G] [Group A] [Group B]

private def hit (S : Series G) (X : Type u) [Group X] (i : Fin S.length) : Prop :=
  FactorHas (fun R _ => Nonempty (R ≃* X)) (S.term i.castSucc) (S.term i.succ)

private lemma matchFactor {S : Series G} {T : Series A} (X : Type u) [Group X]
    (i : Fin S.length) (j : Fin T.length)
    (e : FactorIso (tm S i) (tm S (i+1)) (tm T j) (tm T (j+1))) :
    hit S X i ↔ hit T X j := by
  have p : ∀ (H K : Type u) [Group H] [Group K], Nonempty (H ≃* K) →
      Nonempty (H ≃* X) → Nonempty (K ≃* X) := fun _ _ _ _ ⟨a⟩ ⟨b⟩ => ⟨a.symm.trans b⟩
  unfold hit
  rw [term_castSucc,term_succ,term_castSucc,term_succ]
  exact ⟨factorHas_of_iso p e,factorHas_of_iso p (factorIso_symm e)⟩

private theorem count (S : Series G) (T : Series A) (U : Series B)
    (e : Fin T.length ⊕ Fin U.length ≃ Fin S.length)
    (l : ∀ i : Fin T.length, FactorIso (tm T i) (tm T (i+1))
      (tm S (e (.inl i))) (tm S ((e (.inl i)).val+1)))
    (r : ∀ i : Fin U.length, FactorIso (tm U i) (tm U (i+1))
      (tm S (e (.inr i))) (tm S ((e (.inr i)).val+1))) :
    S.length = T.length + U.length ∧ ∀ (X : Type u) [Group X],
      multiplicity S X = multiplicity T X + multiplicity U X := by
  constructor
  · simpa using (Fintype.card_congr e).symm
  intro X _
  let f := e.subtypeEquiv (p := Sum.elim (hit T X) (hit U X)) (q := hit S X)
    (by rintro (i|i); exact matchFactor X _ _ (l i); exact matchFactor X _ _ (r i))
  have d := Nat.card_congr (f.symm.trans Equiv.subtypeSum)
  rw [Nat.card_sum] at d
  exact d

theorem spliceCount {N : Subgroup G} [N.Normal] {Q : Series (G ⧸ N)} {T : Series N}
    (hQ : Q.IsComposition) (hT : T.IsComposition) (X : Type u) [Group X] :
    multiplicity (splice Q T) X = multiplicity Q X + multiplicity T X :=
  (count (splice Q T) Q T finSumFinEquiv
    (fun i => factorIso_symm (splice_factor_left (isSubnormal_of_factorsHave hQ) T i.2))
    (fun i => factorIso_symm (splice_factor_right Q (isSubnormal_of_factorsHave hT) i.2))).2 X

def Split (S : Series G) (N : Subgroup G) [N.Normal] : Prop :=
  ∃ (T : Series N) (U : Series (G ⧸ N)), T.IsComposition ∧ U.IsComposition ∧
    S.length = T.length + U.length ∧ ∀ (Q : Type u) [Group Q],
      multiplicity S Q = multiplicity T Q + multiplicity U Q

theorem normal (S : Series G) (hS : S.IsComposition) (N : Subgroup G) [N.Normal] : Split S N := by
  classical
  let T := restrict S N
  let U := quotientSeries S N
  let a := fun i : Fin S.length => tm T (i.val+1) ≠ tm T i
  let b := fun i : Fin S.length => tm U (i.val+1) ≠ tm U i
  have alt (i) : b i ↔ ¬ a i := by
    rcases cut hS N i.2 with ⟨h,_,e⟩ | ⟨h,_,e⟩
    · exact iff_of_false (fun t => t e) (fun t => t h)
    · exact iff_of_true h (fun t => t e)
  obtain ⟨t,ht⟩ := exists_reduced_pos T
  obtain ⟨v,hv⟩ := exists_reduced_pos U
  let w : {i // b i} ≃ {i // ¬ a i} := Equiv.subtypeEquivRight alt
  let e := (Equiv.sumCongr t.toEquiv (v.toEquiv.trans w)).trans (Equiv.sumCompl a)
  refine ⟨_,_,restrict_isComposition hS N,quotient_isComposition hS N,
    count S (reduced T) (reduced U) e ?_ ?_⟩
  · intro i
    rw [(ht i).1,(ht i).2]
    rcases cut hS N (t i).1.2 with ⟨_,iso,_⟩ | ⟨_,_,eq⟩
    · exact iso
    · exact absurd eq (t i).2
  · intro i
    rw [(hv i).1,(hv i).2]
    rcases cut hS N (v i).1.2 with ⟨_,_,eq⟩ | ⟨_,iso,_⟩
    · exact absurd eq (v i).2
    · exact iso

