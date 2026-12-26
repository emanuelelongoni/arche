import Arche.Lessons.Undecidable.Universal

namespace Arche.Lessons.Astra.LogicProceduresComputation3.Compose

open Arche.Lessons.Undecidable.Universal
open Computable

/-- Specializing the two-stage evaluator gives a total computable compiler.
Equality of partial values includes divergence, with the domain also stated
explicitly. A single program evaluates every encoded program-input pair. -/
theorem certificate :
    (∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ d e x,
      φ (c d e) x = (φ d x).bind (φ e) ∧
      ((φ (c d e) x).Dom ↔ ∃ h : (φ d x).Dom, (φ e ((φ d x).get h)).Dom)) ∧
    (∃ u : ℕ, ∀ e x, φ u (Nat.pair e x) = φ e x) := by
  constructor
  · let g (z x : ℕ) := (φ (Nat.unpair z).1 x).bind (φ (Nat.unpair z).2)
    have hg : Partrec₂ g :=
      (universal.comp (fst.comp (unpair.comp fst)) snd).bind
        (universal.comp (snd.comp (unpair.comp (fst.comp fst))) snd).to₂
    obtain ⟨s,hs,spec⟩ := specializeInput hg
    refine ⟨fun d e => s (Nat.pair d e),
      hs.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp, ?_⟩
    intro d e x
    rw [spec]
    simp only [g, Nat.unpair_pair]
    exact ⟨trivial, Part.bind_dom⟩
  · obtain ⟨u,hu⟩ := indexOfPart (Partrec₂.unpaired.mpr universal)
    refine ⟨u, fun e x => ?_⟩
    simp [hu, Nat.unpaired]

end Arche.Lessons.Astra.LogicProceduresComputation3.Compose
