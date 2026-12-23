import Mathlib
import Arche.Lessons.Undecidable.Listable

namespace Arche.Lessons.Undecidable.Incompleteness

open Universal Halting Listable

/-- logic.diagonal.incompleteness.proof. Pull back the proof domain along ν. -/
theorem certificate (sentences truth proofs : Set ℕ) (_ht : truth ⊆ sentences)
    (sound : proofs ⊆ truth) (hp : REPred (· ∈ proofs))
    (ν : ℕ → ℕ) (hν : Computable ν) (_hs : ∀ e, ν e ∈ sentences)
    (meaning : ∀ e, ν e ∈ truth ↔ ¬ K e) :
    ∃ e, ν e ∈ truth ∧ ν e ∉ proofs := by
  let P := fun e => ν e ∈ proofs
  obtain ⟨g,hg,H⟩ := searchDomain (reIff.mpr hp)
  have listed : Listed P := domainIff.mpr ⟨g ∘ ν, hg.comp hν, fun e => H (ν e)⟩
  have sub : ∀ e, P e → ¬ K e := fun e h => (meaning e).mp (sound h)
  have missing : ∃ e, ¬ K e ∧ ¬ P e := by
    by_contra! h
    have eq : P = fun e => ¬ K e := funext fun e => propext ⟨sub e,h e⟩
    exact haltListed.2 (eq ▸ listed)
  obtain ⟨e,he,hp'⟩ := missing
  exact ⟨e,(meaning e).mpr he,hp'⟩

/-- The explicit index in the remarks. -/
theorem named (ν : ℕ → ℕ) (hν : Computable ν) (P : ℕ → Prop)
    (hp : REPred P) (sound : ∀ e, P (ν e) → ¬ K e) :
    ∃ e, ¬ K e ∧ ¬ P (ν e) := by
  obtain ⟨g,hg,H⟩ := searchDomain (reIff.mpr hp)
  obtain ⟨e,he⟩ := indexOfPart (hg.comp hν)
  have eq : K e ↔ P (ν e) := by rw [K,he]; exact (H _).symm
  have hn : ¬ K e := fun h => sound e (eq.mp h) h
  exact ⟨e,hn,fun h => hn (eq.mpr h)⟩

end Arche.Lessons.Undecidable.Incompleteness
