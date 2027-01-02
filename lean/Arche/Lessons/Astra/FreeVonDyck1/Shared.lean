import Arche.Lessons.GroupProofs.FreePresentations1.Shared
import Mathlib

namespace Arche.Lessons.Astra.FreeVonDyck1.Shared
open Arche.Lessons.GroupProofs.FreePresentations2.Shared
variable {X H : Type*} [Group H] {R : Set (Word X)} {φ : X → H}

def Extends (R : Set (Word X)) (φ : X → H) (f : Pres R →* H) :=
  ∀ x, f (gen R x) = φ x

def VonDyck (R : Set (Word X)) (φ : X → H) :=
  ((∃ f, Extends R φ f) ↔ ∀ r ∈ R, val φ r = 1) ∧
  ∀ f, Extends R φ f →
    (∀ g, Extends R φ g → g = f) ∧
    (∀ w, f (bar R w) = val φ w) ∧
    f.range = Subgroup.closure (Set.range φ) ∧
    (Function.Surjective f ↔ Subgroup.closure (Set.range φ) = ⊤)

lemma evaluation {f : Pres R →* H} (hf : Extends R φ f) (w : Word X) :
    f (bar R w) = val φ w := by
  rw [bar,map_val,funext hf]

lemma image {f : Pres R →* H} (hf : Extends R φ f) :
    f.range = Subgroup.closure (Set.range φ) := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨w,rfl⟩ := bar_surjective R g
    rw [evaluation hf]
    induction w with
    | nil => exact Subgroup.one_mem _
    | cons l w ih =>
      rw [val_cons]
      apply Subgroup.mul_mem _ _ ih
      have h : φ l.1 ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨_,rfl⟩
      cases l.2
      · exact Subgroup.inv_mem _ h
      · exact h
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨gen R x,hf x⟩

lemma finish (iff : (∃ f, Extends R φ f) ↔ ∀ r ∈ R, val φ r = 1) : VonDyck R φ := by
  refine ⟨iff,fun f hf => ⟨?_,evaluation hf,image hf,?_⟩⟩
  · intro g hg
    apply MonoidHom.ext
    intro x
    obtain ⟨w,rfl⟩ := bar_surjective R x
    rw [evaluation hf,evaluation hg]
  · rw [← image hf,MonoidHom.range_eq_top]

end Arche.Lessons.Astra.FreeVonDyck1.Shared
