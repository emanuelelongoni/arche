import Mathlib
import Arche.Lessons.Undecidable.Universal
namespace Arche.Lessons.Undecidable.Halting
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Universal

def K (x : ℕ) := (φ x x).Dom

/-- logic.diagonal.halting.proof. Search for a zero of successor on positive answers. -/
theorem diagonal : ¬ ComputablePred K := by
  rintro ⟨d,h⟩
  let loop := Nat.rfind fun n => Part.some (decide (n+1 = 0))
  have hl : Partrec fun _ : ℕ => loop := by
    apply Partrec.rfind
    simp only [Nat.succ_ne_zero, decide_false]
    exact (Computable.const false).partrec
  have hn : ¬loop.Dom := by
    intro H
    obtain ⟨n,hv,_⟩ := Nat.rfind_dom.mp H
    simp at hv
  obtain ⟨e,he⟩ := indexOfPart (Partrec.cond h hl (Computable.const 0).partrec)
  have he' := congrFun he e
  change φ e e = cond (decide (K e)) loop (Part.some 0) at he'
  by_cases hk : K e
  · simp only [hk, decide_true, Bool.cond_true] at he'
    exact hn (he' ▸ (show (φ e e).Dom from hk))
  · simp only [hk, decide_false, Bool.cond_false] at he'
    exact hk (by unfold K; rw [he']; trivial)

/-- logic.diagonal.halting.proof. Restrict a putative general test to the diagonal. -/
theorem general : ¬ ComputablePred (fun p : ℕ × ℕ => (φ p.1 p.2).Dom) := by
  rintro ⟨d,h⟩
  exact diagonal ⟨fun x => d (x,x), h.comp (Computable.id.pair Computable.id)⟩

/-- logic.diagonal.false-subset.witness. The ambient predicate always answers yes. -/
theorem counterexample :
    ComputablePred (fun x : ℕ => x ∈ (Set.univ : Set ℕ)) ∧
    {x | K x} ⊆ Set.univ ∧ ¬ ComputablePred K := by
  refine ⟨⟨inferInstance, ?_⟩, Set.subset_univ _, diagonal⟩
  simpa using (Computable.const (α := ℕ) true)


/-- logic.diagonal.halting.proof. Both impossibility claims. -/
theorem halting : ¬ ComputablePred K ∧
    ¬ ComputablePred (fun p : ℕ × ℕ => (φ p.1 p.2).Dom) := ⟨diagonal,general⟩

def DecSet (S : Set ℕ) := ComputablePred (· ∈ S)

theorem count : {S | DecSet S}.Countable ∧ ¬ (Set.univ : Set (Set ℕ)).Countable := by
  constructor
  · apply (Set.countable_range (fun e => {x | 1 ∈ φ e x})).mono
    intro S h
    classical
    obtain ⟨e,he⟩ := indexOfPart (ComputablePred.ite (Computable.const 1)
      (Computable.const 0) (show DecSet S from h)).partrec
    refine ⟨e,?_⟩
    ext x
    change 1 ∈ φ e x ↔ x ∈ S
    rw [he]
    change 1 ∈ Part.some (if x ∈ S then 1 else 0) ↔ _
    by_cases hx : x ∈ S <;> simp [hx]
  · intro h
    obtain ⟨f,hf⟩ := h.exists_surjective (Set.univ_nonempty)
    let D : Set ℕ := {n | n ∉ (f n).val}
    obtain ⟨n,hn⟩ := hf ⟨D,Set.mem_univ _⟩
    have eq : (f n).val = D := congrArg Subtype.val hn
    have bad : n ∈ D ↔ n ∉ D := by
      change n ∉ (f n).val ↔ _
      rw [eq]
    exact iff_not_self bad

theorem closure (A B : Set ℕ) (ha : DecSet A) (hb : DecSet B) :
    DecSet (A ∪ B) ∧ DecSet (A ∩ B) ∧ DecSet Aᶜ := by
  classical
  unfold DecSet at *
  refine ⟨?_,?_,ha.not⟩
  · apply Computable.computablePred
    exact (Primrec.or.to_comp.comp ha.decide hb.decide).of_eq fun x => by simp
  · apply Computable.computablePred
    exact (Primrec.and.to_comp.comp ha.decide hb.decide).of_eq fun x => by simp

theorem finiteDec (A : Set ℕ) (h : A.Finite) : DecSet A := by
  induction A,h using Set.Finite.induction_on with
  | empty =>
    exact ComputablePred.computable_iff.mpr ⟨_,Computable.const false,by ext; simp⟩
  | @insert a s _ _ ih =>
    have one : DecSet {a} :=
      (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const a)).computablePred
    simpa using (closure _ _ one ih).1

/-- logic.diagonal.false-subset.witness. Counterexample, cardinalities and closure. -/
theorem witness :
    (DecSet Set.univ ∧ {x | K x} ⊆ Set.univ ∧ ¬ ComputablePred K) ∧
    ({S | DecSet S}.Countable ∧ ¬ (Set.univ : Set (Set ℕ)).Countable) ∧
    (∀ A B : Set ℕ, DecSet A → DecSet B → DecSet (A ∪ B) ∧ DecSet (A ∩ B) ∧ DecSet Aᶜ) ∧
    (∀ A : Set ℕ, A.Finite → DecSet A) :=
  ⟨counterexample,count,closure,finiteDec⟩

end Arche.Lessons.Undecidable.Halting
