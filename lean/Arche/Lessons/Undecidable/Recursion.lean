import Mathlib
import Arche.Lessons.Undecidable.Universal
namespace Arche.Lessons.Undecidable.Recursion
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Universal

-- The inner evaluation supplies the program number for the outer one.
theorem diagonalizer : ∃ d : ℕ → ℕ, Computable d ∧
    ∀ x z, z ∈ φ x x → φ (d x) = φ z := by
  let g (x y : ℕ) := (φ x x).bind fun z => φ z y
  have hg : Partrec₂ g := (universal.comp fst fst).bind
    (universal.comp snd (snd.comp fst)).to₂
  obtain ⟨d,hd,h⟩ := specializeInput hg
  refine ⟨d,hd,fun x z hz => funext fun y => ?_⟩
  rw [h]
  simp [g, Part.eq_some_iff.mpr hz]

/-- logic.diagonal.recursion-theorem.proof (a). Apply the diagonalizer to v. -/
theorem fixIndex {f : ℕ → ℕ} (hf : Computable f) : ∃ e, φ (f e) = φ e := by
  obtain ⟨d,hd,h⟩ := diagonalizer
  obtain ⟨v,hv⟩ := indexOfPart (hf.comp hd).partrec
  have hvv : f (d v) ∈ φ v v := by rw [hv]; exact Part.mem_some _
  exact ⟨d v, (h v _ hvv).symm⟩

/-- logic.diagonal.recursion-theorem.proof (b). Specialize and use (a). -/
theorem self {g : ℕ → ℕ →. ℕ} (hg : Partrec₂ g) :
    ∃ e, ∀ y, φ e y = g e y := by
  obtain ⟨s,hs,h⟩ := specializeInput hg
  obtain ⟨e,he⟩ := fixIndex hs
  exact ⟨e, fun y => (congrFun he.symm y).trans (h e y)⟩

/-- logic.diagonal.quine. Fix the first projection. -/
theorem quine : ∃ e, ∀ y, φ e y = Part.some e :=
  self (g := fun x _ => Part.some x) fst.partrec


/-- logic.diagonal.recursion-theorem.proof. The index and parameter forms. -/
theorem recursionTheorem :
    (∀ f : ℕ → ℕ, Computable f → ∃ e, φ (f e) = φ e) ∧
    (∀ g : ℕ → ℕ →. ℕ, Partrec₂ g → ∃ e, ∀ y, φ e y = g e y) :=
  ⟨fun _ => fixIndex,fun _ => self⟩

end Arche.Lessons.Undecidable.Recursion
