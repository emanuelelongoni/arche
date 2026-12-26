import Arche.Lessons.Undecidable.Listable

set_option autoImplicit false

namespace Arche.Lessons.Astra.LogicProceduresComputation1.Reduction
open Arche.Lessons.Undecidable
open Universal Halting Listable Computable

variable {S R : ℕ → Prop} {h : ℕ → ℕ}

/-- Compose the characteristic function or the partial program with the same translation. -/
theorem pull (hc : Computable h) (he : ∀ x, S x ↔ R (h x)) :
    (ComputablePred R → ComputablePred S) ∧ (Listed R → Listed S) ∧
    (Computable h ∧ ∀ x, ¬ S x ↔ ¬ R (h x)) := by
  refine ⟨?_, ?_, hc, fun x => not_congr (he x)⟩
  · rintro ⟨d,c⟩
    exact ComputablePred.of_eq (p := fun x => R (h x))
      ⟨fun x => d (h x), c.comp hc⟩ (fun x => (he x).symm)
  · intro hr
    obtain ⟨g,hg,H⟩ := searchDomain hr
    exact domainIff.mpr ⟨_,hg.comp hc,fun x => (he x).trans (H (h x))⟩

/-- Specialize the first input in the program that ignores its second input. -/
theorem complete (A : ℕ → Prop) :
    Listed A ↔ ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, A x ↔ K (h x) := by
  constructor
  · intro ha
    obtain ⟨g,hg,H⟩ := searchDomain ha
    have hg' : Partrec₂ (fun x (_ : ℕ) => g x) := hg.comp fst
    obtain ⟨s,hs,eq⟩ := specializeInput hg'
    refine ⟨s,hs,fun x => ?_⟩
    rw [K,eq]
    exact H x
  · rintro ⟨h,hc,he⟩
    exact (pull hc he).2.1 haltListed.1

/-- All four parts of logic.procedures.reduction.proof. -/
theorem reduction :
    (∀ (S R : ℕ → Prop) (h : ℕ → ℕ), Computable h → (∀ x, S x ↔ R (h x)) →
      (ComputablePred R → ComputablePred S) ∧ (Listed R → Listed S) ∧
      (Computable h ∧ ∀ x, ¬ S x ↔ ¬ R (h x))) ∧
    (∀ A : ℕ → Prop, Listed A ↔ ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, A x ↔ K (h x)) :=
  ⟨fun _ _ _ => pull,complete⟩

theorem unionListed (hs : Listed S) (hr : Listed R) : Listed (fun x => S x ∨ R x) := by
  obtain ⟨Q,⟨d,hq⟩,H⟩ := projectDomain (searchDomain hs)
  obtain ⟨P,⟨e,hp⟩,J⟩ := projectDomain (searchDomain hr)
  let : DecidablePred (fun z => Q z ∨ P z) := fun _ => instDecidableOr
  have hc : ComputablePred (fun z => Q z ∨ P z) := by
    apply Computable.computablePred
    exact (Primrec.or.to_comp.comp hq hp).of_eq fun z => by simp
  exact listProjection ⟨_,hc,fun x => by simp only [H,J,exists_or]⟩

theorem interListed (hs : Listed S) (hr : Listed R) : Listed (fun x => S x ∧ R x) := by
  obtain ⟨g,hg,H⟩ := searchDomain hs
  obtain ⟨f,hf,J⟩ := searchDomain hr
  let sum (x : ℕ) := (g x).bind fun u => (f x).map fun v => u + v
  have hc : Partrec sum := hg.bind ((hf.comp fst).map
    (Primrec.nat_add.to_comp.comp (snd.comp fst) snd).to₂).to₂
  refine domainIff.mpr ⟨sum,hc,fun x => ?_⟩
  simp [sum, H, J, Part.dom_iff_mem]

theorem projectListed (hr : Listed R) : Listed (fun x => ∃ y, R (Nat.pair x y)) := by
  obtain ⟨Q,⟨d,hq⟩,H⟩ := projectDomain (searchDomain hr)
  let f (z : ℕ × ℕ) := (Nat.pair z.1 z.2.unpair.1, z.2.unpair.2)
  have hc : Computable f :=
    (Primrec₂.natPair.to_comp.comp fst (fst.comp (unpair.comp snd))).pair
      (snd.comp (unpair.comp snd))
  refine listProjection ⟨fun z => Q (f z),⟨fun z => d (f z),hq.comp hc⟩,fun x => ?_⟩
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,ht⟩ := (H _).mp hy
    exact ⟨Nat.pair y t,by simpa [f] using ht⟩
  · rintro ⟨z,hz⟩
    exact ⟨z.unpair.1,(H _).mpr ⟨z.unpair.2,hz⟩⟩

/-- Pairs in the projection are coded by Nat.pair. -/
theorem together :
    (∀ S R : ℕ → Prop, Listed S → Listed R →
      Listed (fun x => S x ∨ R x) ∧ Listed (fun x => S x ∧ R x)) ∧
    (∀ R : ℕ → Prop, Listed R → Listed (fun x => ∃ y, R (Nat.pair x y))) ∧
    (∃ S : ℕ → Prop, Listed S ∧ ¬ Listed (fun x => ¬ S x)) :=
  ⟨fun _ _ hs hr => ⟨unionListed hs hr,interListed hs hr⟩,
    fun _ => projectListed,⟨K,haltListed⟩⟩

end Arche.Lessons.Astra.LogicProceduresComputation1.Reduction
