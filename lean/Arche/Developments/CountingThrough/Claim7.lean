import Arche.Lessons.Category.EndsExamples

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim7

/-!
Certificate for the claim `m7` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
"When the two ends meet". `Pointed` is the category of sets with a marked element, `A.point`, and of the
maps that send the mark to the mark. A null object is both initial and terminal.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Null)

universe u v w

/-- Claim `m7`. The set with only the marked element is a null object among the sets with a marked element,
and every null object there has only its mark. For groups `G` and `H` and a group `O` with one element there
is exactly one homomorphism `f : G → O` and exactly one `g : O → H`, and the composite sends every element
of `G` to the neutral element of `H`. -/
theorem certificate :
    (Null (⟨PUnit, PUnit.unit⟩ : Pointed.{u}) ∧
      ∀ A : Pointed.{u}, Null A ↔ ∀ x : A, x = A.point) ∧
    ∀ (G : Type u) (O : Type v) (H : Type w) [Group G] [Group O] [Group H], (∃ a : O, ∀ x, x = a) →
      ∃ (f : G →* O) (g : O →* H), (∀ f' : G →* O, f' = f) ∧ (∀ g' : O →* H, g' = g) ∧
        ∀ x, g.comp f x = 1 := by
  have null (A : Pointed.{u}) : Null A ↔ ∀ x : A, x = A.point :=
    ⟨fun h => (Arche.Lessons.Category.EndsExamples.pointedSets A).1.mpr h.1,
      Arche.Lessons.Category.TerminalObjects.pointedNull A⟩
  refine ⟨⟨(null _).mpr fun _ => rfl, null⟩, fun G O H _ _ _ ⟨a, ha⟩ => ?_⟩
  have one : ∀ x : O, x = 1 := fun x => (ha x).trans (ha 1).symm
  obtain ⟨f, hf⟩ := (Arche.Lessons.Category.TerminalObjects.oneElement one G).2
  obtain ⟨g, hg⟩ := (Arche.Lessons.Category.TerminalObjects.oneElement one H).1
  exact ⟨f, g, hf, hg, fun x => by rw [MonoidHom.comp_apply, one (f x), map_one]⟩

end Arche.Developments.CountingThrough.Claim7
