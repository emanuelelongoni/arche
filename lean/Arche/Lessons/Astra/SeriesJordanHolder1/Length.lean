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

private theorem through (S : Series G) (hS : S.IsComposition) (N : Subgroup G) [hn : N.Normal] :
    Split S N := by
  open Arche.Lessons.GroupSeries.RefineToComposition in
    obtain ⟨C,hC,k,hk,rfl⟩ := exists_through (refine_against_composition_series G S hS).1
      (Subgroup.Normal.isSubnormal hn)
  let T := Arche.Lessons.GroupSeries.RefineToComposition.below C k
  let Q := Arche.Lessons.GroupSeries.RefineToComposition.above C (N := tm C k) (p := k) rfl
  have ht : T.IsComposition := Arche.Lessons.GroupSeries.RefineToComposition.below_isComposition hC k
  have hq : Q.IsComposition := Arche.Lessons.GroupSeries.RefineToComposition.above_isComposition hC rfl hk
  have hc : (splice Q T).IsComposition := splice_factorsHave isSimpleGroup_invariant hq ht
  have eq := by_refinements S (splice Q T) hS hc
  refine ⟨T,Q,ht,hq,eq.length_eq.trans (Nat.add_comm Q.length T.length),?_⟩
  intro X _
  rw [eq.multiplicity_eq,spliceCount hq ht, Nat.add_comm]

def Claim (S : Series G) : Prop :=
  (∀ (N : Subgroup G) [N.Normal], Split S N ∧
    ∀ (T : Series N) (Q : Series (G ⧸ N)), T.IsComposition → Q.IsComposition →
      S.length = T.length + Q.length ∧ ∀ (X : Type u) [Group X],
        multiplicity S X = multiplicity T X + multiplicity Q X) ∧
  ∀ H : Subgroup G, H.IsSubnormal → (∃ T : Series H, T.IsComposition) ∧
    ∀ T : Series H, T.IsComposition → ∀ (X : Type u) [Group X], multiplicity T X ≤ multiplicity S X

private theorem conclude
    (step : ∀ {K : Type u} [Group K] (C : Series K), C.IsComposition →
      ∀ (N : Subgroup K) [N.Normal], Split C N)
    (S : Series G) (hS : S.IsComposition) : Claim S := by
  constructor
  · intro N _
    refine ⟨step S hS N,?_⟩
    obtain ⟨A,B,a,b,l,m⟩ := step S hS N
    intro T Q t q
    have e := by_refinements A T a t
    have f := by_refinements B Q b q
    exact ⟨by rw [l,e.length_eq,f.length_eq],fun X _ => by
      rw [m X,e.multiplicity_eq X,f.multiplicity_eq X]⟩
  intro H h
  suffices ∃ T : Series H, T.IsComposition ∧
      ∀ (X : Type u) [Group X], multiplicity T X ≤ multiplicity S X by
    obtain ⟨T,t,m⟩ := this
    refine ⟨⟨T,t⟩,fun U u X _ => ?_⟩
    rw [(by_refinements U T u t).multiplicity_eq X]
    exact m X
  induction h with
  | top =>
    let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
    refine ⟨transport S e,transport_factorsHave isSimpleGroup_invariant hS e,fun X _ => ?_⟩
    exact (multiplicity_of_equivalent (transport_equivalent
      (isSubnormal_of_factorsHave hS) e) X).ge
  | step H K le _ hn ih =>
    obtain ⟨C,c,m⟩ := ih
    obtain ⟨T,Q,t,_,_,eq⟩ := step C c (H.subgroupOf K)
    let e := Subgroup.subgroupOfEquivOfLe le
    refine ⟨transport T e,transport_factorsHave isSimpleGroup_invariant t e,fun X _ => ?_⟩
    rw [← multiplicity_of_equivalent (transport_equivalent (isSubnormal_of_factorsHave t) e) X]
    apply le_trans _ (m X)
    rw [eq]
    exact Nat.le_add_right _ _

theorem byCutting (S : Series G) (hS : S.IsComposition) : Claim S :=
  conclude normal S hS

theorem byRefining (S : Series G) (hS : S.IsComposition) : Claim S :=
  conclude through S hS

end Arche.Lessons.Astra.SeriesJordanHolder1.Length
