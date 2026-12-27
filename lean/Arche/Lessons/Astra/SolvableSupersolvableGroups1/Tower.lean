import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Induct
import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Sort
import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Consequences

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Tower

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors Shared

variable {G : Type*} [Group G] {A B : Subgroup G} {l : List ℕ}

private lemma terms (h : Chain A B l) :
    ∃ f : ℕ → Subgroup G, f 0 = A ∧ f l.length = B ∧ (∀ i, (f i).Normal) ∧
      ∀ i, ∀ hi : i < l.length, f (i+1) ≤ f i ∧ (f (i+1)).relIndex (f i) = l[i] := by
  induction h with
  | nil ha => exact ⟨fun _ => _,rfl,rfl,fun _ => ha,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | @cons X Y Z p t hn le idx hp _ ih =>
    obtain ⟨f,h0,hl,normal,step⟩ := ih
    refine ⟨fun i => Nat.casesOn i X f,rfl,hl,?_,?_⟩
    · rintro (_|i)
      · exact hn
      · exact normal i
    · rintro (_|i) hi
      · change f 0 ≤ X ∧ (f 0).relIndex X = p
        rw [h0]
        exact ⟨le,idx⟩
      · exact step i (Nat.lt_of_succ_lt_succ hi)

private lemma cut (h : Chain A B l) (a b : List ℕ) (e : l = a ++ b) :
    ∃ H : Subgroup G, H.Normal ∧ Chain A H a ∧ Chain H B b := by
  induction a generalizing A l with
  | nil =>
    simp only [List.nil_append] at e
    subst l
    have n : A.Normal := by cases h with | nil n | cons n => exact n
    exact ⟨_,n,.nil n,h⟩
  | cons x xs ih =>
    subst l
    cases h with
    | cons n le idx hp tail =>
      obtain ⟨H,nh,h1,h2⟩ := ih tail rfl
      exact ⟨H,nh,.cons n le idx hp h1,h2⟩

/-- The canonical factor list is increasing with repetitions. Its suffixes
give every initial product when the tower is read from the bottom. -/
def Claim (G : Type*) [Group G] : Prop :=
  (∃ S : Series G, S.IsChief ∧ S.length = (Nat.card G).primeFactorsList.length ∧
    ∀ i, ∀ hi : i < (Nat.card G).primeFactorsList.length,
      (tm S (i+1)).relIndex (tm S i) = (Nat.card G).primeFactorsList[i]) ∧
  (∀ a b : List ℕ, (Nat.card G).primeFactorsList = a ++ b →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = b.prod ∧ H.index = a.prod) ∧
  (∀ p : ℕ, ∀ [Fact p.Prime], p ∣ Nat.card G →
    (∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) →
    ∀ P : Sylow p G, P.Normal ∧ ∀ Q : Sylow p G, Q = P) ∧
  (∀ p : ℕ, p.Prime → p ∣ Nat.card G →
    (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) →
    ∃ H : Subgroup G, H.Normal ∧ H.index = p)

variable [Finite G]

private lemma finish (h : Chain (⊤ : Subgroup G) ⊥ l) (sorted : l.Pairwise (· ≤ ·)) :
    Claim G := by
  have perm := Nat.primeFactorsList_unique
    (show l.prod = Nat.card G by rw [h.prod,relIndex_bot_left,card_top]) h.primes
  have e := List.Perm.eq_of_pairwise' sorted (Nat.primeFactorsList_sorted _).pairwise perm
  subst l
  have piece (a b : List ℕ) (eq : (Nat.card G).primeFactorsList = a ++ b) :
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = b.prod ∧ H.index = a.prod := by
    obtain ⟨H,n,h1,h2⟩ := cut h a b eq
    exact ⟨H,n,by rw [h2.prod,relIndex_bot_left],by rw [h1.prod,relIndex_top_right]⟩
  refine ⟨?_,piece,Consequences.consequences G piece⟩
  obtain ⟨f,zero,last,n,step⟩ := terms h
  let S := mkSeries _ f zero last (fun i hi => (step i hi).1)
  have hn : S.IsNormal := fun i => n i
  have eq (i : ℕ) (hi : i < (Nat.card G).primeFactorsList.length) :
      (tm S (i+1)).relIndex (tm S i) = (Nat.card G).primeFactorsList[i] := by
    unfold S
    rw [tm_mkSeries hi,tm_mkSeries hi.le]
    exact (step i hi).2
  refine ⟨S,isChief_of_prime_steps hn (factorsHave_iff.mpr ?_),rfl,eq⟩
  intro i hi
  have := isNormal_iff.mp hn (i+1)
  apply primeFactor_iff.mpr
  rw [eq i hi]
  exact Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)

theorem induct (h : IsSupersolvable G) : Claim G := by
  obtain ⟨_,c,s⟩ := Induct.tower G h
  exact finish c s

theorem exchange (h : IsSupersolvable G) : Claim G := by
  obtain ⟨S,hn,hf⟩ := prime_steps_of_cyclic h
  obtain ⟨l,c⟩ := below hn hf 0
  rw [tm_zero] at c
  obtain ⟨_,c',s⟩ := Sort.sorted c
  exact finish c' s

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Tower
