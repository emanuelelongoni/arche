import Arche.Lessons.Undecidable.Halting

namespace Arche.Lessons.Astra.LogicProceduresComputation1.Exceptions

open Arche.Lessons.Undecidable.Universal
open Arche.Lessons.Undecidable.Halting

/-- Step 1. Negate the old Boolean answer exactly at m. -/
private lemma oneChange (S : Set ℕ) (hs : DecSet S) (m : ℕ) :
    DecSet {x | if x = m then x ∉ S else x ∈ S} := by
  classical
  unfold DecSet at hs ⊢
  apply ComputablePred.computable_iff.mpr
  have test : Computable (fun x : ℕ => decide (x = m)) :=
    Primrec.eq.decide.to_comp.comp Computable.id (Computable.const m)
  refine ⟨_,test.cond hs.not.decide hs.decide,?_⟩
  funext x
  by_cases e : x = m <;> simp [e]

private lemma correct (E : Set ℕ) (he : E.Finite) :
    ∀ S T : Set ℕ, DecSet S → (∀ x, x ∈ E ↔ ¬ (x ∈ S ↔ x ∈ T)) → DecSet T := by
  induction E,he using Set.Finite.induction_on with
  | empty =>
    intro S T hs h
    have e : S = T := by ext x; simpa using h x
    exact e ▸ hs
  | @insert m E hm _ ih =>
    intro S T hs h
    refine ih _ T (oneChange S hs m) ?_
    intro x
    by_cases e : x = m
    · subst x
      have flip := (h m).mp (Set.mem_insert _ _)
      simp only [Set.mem_ofPred_eq, ite_true]
      tauto
    · simpa [e] using h x

/-- logic.procedures.exceptions.proof. The exceptional set is precisely the
symmetric difference. For part (b), a single missing m bounds the set. -/
theorem exceptions :
    (∀ S T : Set ℕ, DecSet S → ((S \ T) ∪ (T \ S)).Finite → DecSet T) ∧
    (∀ S : Set ℕ, S.Finite → DecSet S) ∧
    (∀ S : Set ℕ, (∀ n : ℕ, n+1 ∈ S → n ∈ S) → DecSet S) := by
  have changeMany (S T : Set ℕ) (hs : DecSet S) (h : ((S \ T) ∪ (T \ S)).Finite) :
      DecSet T := by
    refine correct _ h S T hs ?_
    intro x
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have empty : DecSet ∅ :=
    ComputablePred.computable_iff.mpr ⟨_,Computable.const false,by ext; simp⟩
  have finite (S : Set ℕ) (hs : S.Finite) : DecSet S :=
    changeMany ∅ S empty (by simpa using hs)
  refine ⟨changeMany,finite,?_⟩
  intro S down
  by_cases all : ∀ n : ℕ, n ∈ S
  · exact ComputablePred.computable_iff.mpr ⟨_,Computable.const true,by ext; simp [all]⟩
  obtain ⟨m,hm⟩ := not_forall.mp all
  have absent (k : ℕ) (hk : m ≤ k) : k ∉ S := by
    induction k, hk using Nat.le_induction with
    | base => exact hm
    | succ k _ ih => exact fun h => ih (down k h)
  exact finite S ((Set.finite_Iio m).subset fun k h => lt_of_not_ge fun hk => absent k hk h)

/-- logic.procedures.waiting-time.proof. The clock of the universal
numbering encodes a timeout by zero and a returned value y by y+1. -/
theorem waitingTime (w : ℕ → ℕ) (hw : Computable w) :
    DecSet {e | 0 < clock ((e,e),w e)} ∧
    {e | 0 < clock ((e,e),w e)} ⊆ {e | K e} ∧
    {e | K e ∧ ¬ 0 < clock ((e,e),w e)}.Infinite := by
  let D := {e | 0 < clock ((e,e),w e)}
  have test : Computable (fun e => clock ((e,e),w e)) :=
    timed.1.to_comp.comp ((Computable.id.pair Computable.id).pair hw)
  have hd : DecSet D :=
    (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) test).computablePred
  have sub : D ⊆ {e | K e} := by
    intro e he
    obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    exact (timed.2.2.2.1 e e (w e) y hy).fst
  refine ⟨hd,sub,?_⟩
  intro fin
  apply diagonal
  apply exceptions.1 D {e | K e} hd
  rw [Set.sdiff_eq_empty.mpr sub,Set.empty_union]
  exact fin

end Arche.Lessons.Astra.LogicProceduresComputation1.Exceptions
