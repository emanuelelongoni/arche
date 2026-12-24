import Mathlib

namespace Arche.Lessons.TruthInStructures.Los

-- Induction and quotient calculations adapted from Mathlib/ModelTheory/Ultraproducts.lean.
-- Copyright (c) 2022 Aaron Anderson. Apache 2.0.
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
universe u v
variable {α : Type*} {M : α → Type*} {u : Ultrafilter α}
variable {L : FirstOrder.Language.{u,v}} [∀ a, L.Structure (M a)]

/-- logic.models.los.proof, step 1. -/
theorem compatible {n : ℕ} (x y : Fin n → ∀ a, M a)
    (h : ∀ j, ∀ᶠ i in u, x j i = y j i) :
    (∀ f : L.Functions n, ∀ᶠ i in u,
      funMap f (fun j => x j i) = funMap f (fun j => y j i)) ∧
    (∀ r : L.Relations n, (∀ᶠ i in u, RelMap r (fun j => x j i)) ↔
      ∀ᶠ i in u, RelMap r (fun j => y j i)) := by
  have same : ∀ᶠ i in u, (fun j => x j i) = fun j => y j i :=
    (eventually_all.mpr h).mono fun _ hi => funext hi
  exact ⟨fun f => same.mono fun _ hi => congrArg (funMap f) hi,
    fun r => eventually_congr (same.mono fun _ hi => by rw [hi])⟩

/-- logic.models.los.proof, transitivity by intersection. -/
theorem transitive (x y z : ∀ a, M a) (h : ∀ᶠ i in u, x i = y i)
    (g : ∀ᶠ i in u, y i = z i) : ∀ᶠ i in u, x i = z i :=
  (h.and g).mono fun _ hi => hi.1.trans hi.2

/-- logic.models.los.proof, equivalence on representatives. -/
theorem equivalent : Equivalence (fun x y : ∀ a, M a => ∀ᶠ i in u, x i = y i) :=
  ⟨fun _ => Eventually.of_forall fun _ => rfl,
   fun h => h.mono fun _ eq => eq.symm,
   fun {x y z} => transitive x y z⟩

open Ultraproduct in
/-- logic.models.los.proof, the term calculation in step 2. -/
theorem termValue {β : Type*} (x : β → ∀ a, M a) (t : L.Term β) :
    (t.realize fun i => (x i : (u : Filter α).Product M)) =
      (fun a => t.realize fun i => x i a : (u : Filter α).Product M) := by
  convert!
    @Term.realize_quotient_mk' L _ ((u : Filter α).productSetoid M)
      (Ultraproduct.setoidPrestructure M u) _ t x using 2
  ext a
  induction t with
  | var => rfl
  | func _ _ t_ih => simp only [Term.realize, t_ih]; rfl

variable [∀ a : α, Nonempty (M a)]

private theorem witnesses (P : ∀ a, M a → Prop) :
    (∃ c : ∀ a, M a, ∀ᶠ i in u, P i (c i)) ↔ ∀ᶠ i in u, ∃ d, P i d := by
  constructor
  · rintro ⟨c,h⟩
    exact h.mono fun i hi => ⟨c i, hi⟩
  · intro h
    exact ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

/-- logic.models.los.proof, atomic cases and induction using the dual universal binder. -/
theorem transfer {β : Type*} {n : ℕ} (φ : L.BoundedFormula β n)
    (x : β → ∀ a, M a) (v : Fin n → ∀ a, M a) :
    (φ.Realize (fun i : β => (x i : (u : Filter α).Product M))
        (fun i => (v i : (u : Filter α).Product M))) ↔
      ∀ᶠ a : α in u, φ.Realize (fun i : β => x i a) fun i => v i a := by
  induction φ with
  | falsum => simp only [BoundedFormula.Realize, eventually_const]
  | equal =>
    have h2 : ∀ a : α, (Sum.elim (fun i : β => x i a) fun i => v i a) = fun i => Sum.elim x v i a :=
      fun a => funext fun i => Sum.casesOn i (fun i => rfl) fun i => rfl
    simp only [BoundedFormula.Realize, h2]
    erw [(Sum.comp_elim ((↑) : (∀ a, M a) → (u : Filter α).Product M) x v).symm,
      termValue, termValue]
    exact Quotient.eq''
  | rel =>
    have h2 : ∀ a : α, (Sum.elim (fun i : β => x i a) fun i => v i a) = fun i => Sum.elim x v i a :=
      fun a => funext fun i => Sum.casesOn i (fun i => rfl) fun i => rfl
    simp only [BoundedFormula.Realize, h2]
    erw [(Sum.comp_elim ((↑) : (∀ a, M a) → (u : Filter α).Product M) x v).symm]
    conv_lhs => enter [2, i]; erw [termValue]
    apply relMap_quotient_mk'
  | imp _ _ ih ih' =>
    simp only [BoundedFormula.Realize, ih v, ih' v]
    rw [Ultrafilter.eventually_imp]
  | @all k φ ih =>
    simp only [BoundedFormula.Realize]
    apply Iff.trans (b := ∀ m : ∀ a : α, M a,
      φ.Realize (fun i : β => (x i : (u : Filter α).Product M))
        (Fin.snoc (((↑) : (∀ a, M a) → (u : Filter α).Product M) ∘ v)
          (m : (u : Filter α).Product M)))
    · exact Quotient.forall
    have h' :
      ∀ (m : ∀ a, M a) (a : α),
        (fun i : Fin (k + 1) => (Fin.snoc v m : _ → ∀ a, M a) i a) =
          Fin.snoc (fun i : Fin k => v i a) (m a) := by
      refine fun m a => funext (Fin.reverseInduction ?_ fun i _ => ?_)
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    simp only [← Fin.comp_snoc]
    simp only [Function.comp_def, ih, h']

    constructor
    · contrapose!
      intro h
      exact (witnesses (u := u) (M := M) (fun a m =>
        ¬φ.Realize (fun i => x i a) (Fin.snoc (fun i => v i a) m))).mpr h
    · exact fun h m => h.mono fun a ha => ha (m a)

/-- logic.models.los.proof for arbitrary free assignments. -/
theorem los {β : Type*} (φ : L.Formula β) (x : β → ∀ a, M a) :
    (φ.Realize fun i => (x i : (u : Filter α).Product M)) ↔
      ∀ᶠ a : α in u, φ.Realize fun i => x i a := by
  simp_rw [Formula.Realize, ← transfer φ x, iff_eq_eq]
  exact congr rfl (Subsingleton.elim _ _)



end Arche.Lessons.TruthInStructures.Los
