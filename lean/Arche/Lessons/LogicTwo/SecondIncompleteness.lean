import Foundation.FirstOrder.Incompleteness.StandardProvability
import Arche.Lessons.Modal.Loeb

/-!
Gödel's second incompleteness theorem as the case `A = ⊥` of Löb's abstract theorem
(`Arche.Lessons.Modal.Loeb`), applied to arithmetic with Foundation's standard provability
predicate. Foundation supplies the derivability conditions (D1), (D2), (D3), the diagonal lemma and
the completeness theorem for arithmetic theories.
-/

namespace Arche.Lessons.LogicTwo.SecondIncompleteness

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic ProvabilityAbstraction
open Arche.Lessons.Modal.Loeb

variable (T : ArithmeticTheory) [T.Δ₁] [𝗣𝗔 ⪯ T]

/-- `□A` is the standard provability predicate of `T`. -/
noncomputable abbrev box (σ : ArithmeticSentence) : ArithmeticSentence := T.standardProvability σ

/-- Sentences of arithmetic with `⊥`, `→` and `□`. -/
noncomputable def arith : Sentences ArithmeticSentence where
  bot := ⊥
  imp a b := a 🡒 b
  box := box T

/-- The theorems of `T`. -/
def thms : Set ArithmeticSentence := {σ | T ⊢ σ}

omit [𝗣𝗔 ⪯ T] in
lemma realize (M : Type) [ORingStructure M] (s : ℕ → ArithmeticSentence) (f : P) :
    M↓[ℒₒᵣ] ⊧ (arith T).put s f ↔ f.val (fun n => M↓[ℒₒᵣ] ⊧ s n) := by
  induction f with
  | var n => rfl
  | bot => simp [Sentences.put, P.val, arith]
  | imp a b iha ihb =>
    simp only [Sentences.put, P.val, arith] at *
    rw [Semantics.Imp.models_imply, iha, ihb]

instance sigmaOne : 𝗜𝚺₁ ⪯ T := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance
instance eqT : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗜𝚺₁) inferInstance inferInstance
instance paMinus : 𝗣𝗔⁻ ⪯ T := WeakerThan.trans (𝓣 := 𝗜𝚺₁) inferInstance inferInstance

/-- Step 1: the theorems of `T` with `□` satisfy the assumptions of `logic.modal.loeb`. -/
lemma assumptions : Theorems (arith T) (thms T) where
  taut f hf s := Arithmetic.complete T _ fun M _ _ => (realize T M s f).mpr (hf _)
  mp {a b} ha hab := (show T ⊢ a 🡒 b from hab) ⨀ ha
  nec ha := show T ⊢ _ from WeakerThan.pbl (provable_D1 (T := T) ha)
  dist a b := show T ⊢ _ from WeakerThan.pbl (provable_D2 (T := T) (σ := a) (π := b))
  four a := show T ⊢ _ from WeakerThan.pbl (provable_D3 (T := T) (σ := a))

/-- Step 1: the diagonal lemma, applied to `Prov_T(x) → A`. -/
lemma diagonal : Diagonal (arith T) (thms T) := by
  intro a
  refine ⟨kreisel T.standardProvability a, ?_⟩
  have h : T ⊢ kreisel T.standardProvability a 🡘
      (T.standardProvability (kreisel T.standardProvability a) 🡒 a) :=
    WeakerThan.pbl kreisel_spec
  show T ⊢ _
  simp only [Sentences.iff, Sentences.and, Sentences.neg, arith, box]
  cl_prover [h]

/-- logic.diagonal.second-incompleteness.proof. (a) A consistent `T` does not prove
`Con_T = ¬□⊥`. (b) `T + ¬Con_T` is consistent, proves `¬Con_T`, and the natural numbers are not
a model of it. -/
theorem secondIncompleteness [Consistent T] :
    T ⊬ T.standardProvability.con ∧
    Consistent (insert (∼T.standardProvability.con) T) ∧
    insert (∼T.standardProvability.con) T ⊢ ∼T.standardProvability.con ∧
    ¬ ℕ↓[ℒₒᵣ] ⊧ ∼T.standardProvability.con := by
  have loeb := (loeb (assumptions T) (diagonal T)).2.2
  have bot : (⊥ : ArithmeticSentence) ∉ thms T := Consistent.not_bot (𝓢 := T)
  -- Step 2, part (a)
  have a : T ⊬ T.standardProvability.con := by
    intro h
    apply loeb bot
    show T ⊢ T.standardProvability ⊥ 🡒 ⊥
    simp only [Provability.con] at h
    cl_prover [h]
  refine ⟨a, ?_, Entailment.by_axm (by simp), ?_⟩
  -- Step 3, part (b)
  · apply consistent_iff_unprovable_bot.mpr
    intro h
    apply a
    have h' : T ⊢ ∼T.standardProvability.con 🡒 ⊥ := deduction h
    cl_prover [h']
  · intro h
    have : T ⊢ ⊥ := by
      have := models_standardProvability_iff (T := T) (σ := ⊥)
      simp only [Provability.con] at h
      exact this.mp (by simpa using h)
    exact Consistent.not_bot (𝓢 := T) this

end Arche.Lessons.LogicTwo.SecondIncompleteness
