import Arche.Lessons.Undecidable.Universal

namespace Arche.Lessons.Next.N13Procedures.Compose
open Arche.Lessons.Undecidable.Universal

/-- Step 1: build the pair of `d` and `e` into the program that first runs `φ d` and then `φ e`. -/
theorem compose_index : ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧
    ∀ d e x, φ (c d e) x = (φ d x).bind (φ e) := by
  let g (z x : ℕ) : Part ℕ := (φ z.unpair.1 x).bind (φ z.unpair.2)
  have hu : Computable fun p : ℕ × ℕ => p.1.unpair := Computable.unpair.comp Computable.fst
  have hg : Partrec₂ g :=
    (universal.comp (Computable.fst.comp hu) Computable.snd).bind
      (universal.comp (Computable.snd.comp (hu.comp Computable.fst)) Computable.snd).to₂
  obtain ⟨s, hs, H⟩ := specializeInput hg
  exact ⟨fun d e => s (Nat.pair d e), hs.comp Primrec₂.natPair.to_comp,
    fun d e x => by rw [H]; simp [g]⟩

/-- Step 2: `e` and `x` can be computed from the number of the pair. -/
theorem universal_index : ∃ u, ∀ e x, φ u (Nat.pair e x) = φ e x := by
  have h : Partrec fun z : ℕ => φ z.unpair.1 z.unpair.2 :=
    universal.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
  obtain ⟨u, hu⟩ := indexOfPart h
  exact ⟨u, fun e x => by rw [hu]; simp⟩

/-- x.logic.procedures.compose.solution. Parts (a), with the domain of the left side, and (b). -/
theorem compose :
    (∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ d e x,
      φ (c d e) x = (φ d x).bind (φ e) ∧
      ((φ (c d e) x).Dom ↔ ∃ y ∈ φ d x, (φ e y).Dom)) ∧
    ∃ u, ∀ e x, φ u (Nat.pair e x) = φ e x := by
  obtain ⟨c, hc, H⟩ := compose_index
  refine ⟨⟨c, hc, fun d e x => ⟨H d e x, ?_⟩⟩, universal_index⟩
  rw [H]
  refine Part.bind_dom.trans ?_
  exact ⟨fun ⟨h, h'⟩ => ⟨_, Part.get_mem h, h'⟩, fun ⟨y, hy, h⟩ =>
    ⟨hy.fst, by rwa [Part.get_eq_of_mem hy]⟩⟩

end Arche.Lessons.Next.N13Procedures.Compose
