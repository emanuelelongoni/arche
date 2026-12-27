import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shared
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table
import Arche.Lessons.GroupSeries.OrderFromFactors
import Arche.Lessons.GroupSeries.UnrefinableSeries

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Orders

open Arche.Lessons.Catalogue.Sylow SharedS06 Subgroup
open Arche.Lessons.Astra.ClassificationOrderCompleteness1
open Arche.Lessons.GroupSeries Defs UnrefinableSeries OrderFromFactors
open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shared
open scoped SemidirectProduct

variable {G : Type*} [Group G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

lemma pq (lt : p < q) : Two G p q ↔ Nat.card G = p*q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  refine ⟨order,fun h => ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  have hg := h.trans (mul_comm _ _)
  have nd := Nat.not_dvd_of_pos_of_lt hp.pos lt
  obtain ⟨S⟩ := Sylow.nonempty (p := q) (G := G)
  have hc := sylowCard hq hg nd S
  have := normalOfOne hq hg nd (oneOfLt hq hp.pos lt hg) S hc
  exact fromNormal h S hc

theorem primeList.{v} (lt : p < q) : ListPQ.{v} p q := by
  obtain ⟨_,h,k⟩ := OrderPQSemidirect.classification.{v} (Fact.out : p.Prime) lt
  refine ⟨models.1,fun hd G _ hg => (h hd G ((pq lt).mp hg)).2,fun hd => ?_⟩
  obtain ⟨N,_,⟨_,nab,_⟩,all,_,_,⟨⟨φ,hφ⟩,f⟩,_⟩ := k hd
  obtain ⟨e⟩ := f φ hφ
  refine ⟨φ,semidirect φ hφ,models.2 φ,fun G _ hg => ?_⟩
  exact (all G ((pq lt).mp hg)).imp_right (fun h => h.map fun a => a.trans e)

noncomputable def size (S : Series G) (i : Fin S.length) :=
  (S.term i.succ).relIndex (S.term i.castSucc)

def Three (G : Type*) [Group G] : Prop :=
  ∃ S : Series G, S.IsComposition ∧
    (List.ofFn (size S)).Perm [2,2,3] ∧ ∀ i : Fin S.length,
      FactorHas (fun Q _ => Nonempty (Q ≃* C (size S i))) (S.term i.castSucc) (S.term i.succ)

lemma prod (S : Series G) : (List.ofFn (size S)).prod = Nat.card G := by
  rw [List.prod_ofFn,← Subgroup.index_bot,← S.last]
  exact (index_of_chain S.length S.term S.first S.step).2.symm

lemma twelve : Three G ↔ Nat.card G = 12 := by
  constructor
  · rintro ⟨S,_,hp,_⟩
    exact ((prod S).symm.trans hp.prod_eq).trans (by decide)
  · intro hg
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨S,hS⟩ := exists_composition_by_descent G
    have prime (i : Fin S.length) : (size S i).Prime := by
      obtain ⟨n,h⟩ := hS i
      have d : size S i ∣ Nat.card G := by
        rw [← prod S,List.prod_ofFn]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact (NoSimpleGroupBelowSixty.order_by_order
        (G := Factor (S.term i.castSucc) (S.term i.succ))
        (show size S i < 60 from lt_of_le_of_lt (Nat.le_of_dvd (by omega) d) (by omega))).1
    refine ⟨S,hS,?_,fun i => ?_⟩
    · have eq := Nat.primeFactorsList_unique (n := 12) (l := [2,2,3]) (by decide)
        (by simp;norm_num)
      refine List.Perm.trans ?_ eq.symm
      apply Nat.primeFactorsList_unique ((prod S).trans hg)
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact prime i
    · obtain ⟨n,h⟩ := hS i
      have := Fact.mk (prime i)
      exact ⟨n,⟨mulEquivOfPrimeCardEq (p := size S i) rfl (cardC _)⟩⟩

def Five (G : Type*) [Group G] : Prop :=
  Nonempty (G ≃* C 12) ∨ Nonempty (G ≃* C 6 × C 2) ∨ Nonempty (G ≃* Action.A) ∨
    Nonempty (G ≃* DihedralGroup 6) ∨ Nonempty (G ≃* QuaternionGroup 3)

lemma five : Three G ↔ Five G := by
  rw [twelve]
  constructor
  · intro h
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    obtain ⟨_,_,rows⟩ := Table.classification h P
    rcases rows with ⟨_,_,_,_,e⟩ | ⟨_,⟨_,_,⟨_,e⟩|⟨_,e⟩⟩|⟨_,_,⟨_,e⟩|⟨_,e⟩⟩⟩ <;>
      unfold Five <;> tauto
  · unfold Five
    rintro (⟨e⟩|⟨e⟩|⟨e⟩|⟨e⟩|⟨e⟩) <;> rw [Nat.card_congr e.some.toEquiv]
    · exact cardC _
    · rw [Nat.card_prod,cardC,cardC]
    · exact alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide

theorem byOrder.{v} (lt : p < q) :
    (∀ (H : Type v) [Group H], Two H p q ↔ Nat.card H = p*q) ∧
    ListPQ.{v} p q ∧
    (∀ (H : Type v) [Group H], (Three H ↔ Nat.card H = 12) ∧ (Three H ↔ Five H)) ∧
    Arche.Lessons.Products.SemidirectOrderTwelve.PairwiseDistinct :=
  ⟨fun _ _ => pq lt, primeList lt, fun _ _ => ⟨twelve,five⟩,Tags.distinct⟩

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Orders
