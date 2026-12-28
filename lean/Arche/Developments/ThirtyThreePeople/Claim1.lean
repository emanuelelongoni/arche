import Arche.Lessons.Descriptions

set_option autoImplicit false

namespace Arche.Developments.ThirtyThreePeople.Claim1

/-!
Certificate for the claim `m1` of `dev.phil.absent.gap.thirty-three-people`: the two ways out in the
section "What yes and no both need".

Sentences with gaps, the denial `deny` and Russell's readings `The` and `Narrow` are those of
`Arche.Lessons.Descriptions`.
-/

open Arche.Lessons.Descriptions

section

variable {Ω M : Type*} (King Bald : Ω → M → Prop)

open Classical in
/-- "Exactly one is king and he is bald", in Russell's reading: `King w x` says that `x` is king in the
situation `w`. The sentence is true or false in every situation. -/
noncomputable def kingBald : Gapped Ω := fun w => some (decide (The (King w) (Bald w)))

open Classical in
/-- "Exactly one is king and he is not bald", in the same reading. -/
noncomputable def kingNotBald : Gapped Ω := fun w => some (decide (Narrow (King w) (Bald w)))

/-- The set of the situations in which exactly one is king. -/
def oneKing : Set Ω := {w | ExactlyOne (King w)}

end

/-- The claim `m1`. First the two ways out, for all sentences `S`, `T` and every `P` that is not
everything. Then, for all situations and all people: the two sentences about the king have no gap, each
of them is true only where exactly one is king, and in a situation `w` without a king the condition
fails, both sentences are false and the denial of the first is true, so neither sentence is the denial
of the other. Last, there are situations of this kind. -/
theorem certificate :
    (∀ (Ω : Type*) (S T : Gapped Ω) (P : Set Ω), P ≠ Set.univ →
      (∀ w, S w = some true → w ∈ P) → (∀ w, T w = some true → w ∈ P) →
      ¬ NoGap S ∨ T ≠ deny S) ∧
    (∀ (Ω M : Type*) (King Bald : Ω → M → Prop),
      (NoGap (kingBald King Bald) ∧ NoGap (kingNotBald King Bald)) ∧
      (∀ w, kingBald King Bald w = some true ↔ The (King w) (Bald w)) ∧
      (∀ w, kingNotBald King Bald w = some true ↔ Narrow (King w) (Bald w)) ∧
      (∀ w, kingBald King Bald w = some true → w ∈ oneKing King) ∧
      (∀ w, kingNotBald King Bald w = some true → w ∈ oneKing King) ∧
      ∀ w, (∀ x, ¬ King w x) →
        w ∉ oneKing King ∧ oneKing King ≠ Set.univ ∧
        kingBald King Bald w = some false ∧ kingNotBald King Bald w = some false ∧
        deny (kingBald King Bald) w = some true ∧
        kingNotBald King Bald ≠ deny (kingBald King Bald) ∧
        kingBald King Bald ≠ deny (kingNotBald King Bald)) ∧
    ∃ (King : Bool → Bool → Prop) (w w' : Bool), (∀ x, ¬ King w x) ∧ w' ∈ oneKing King := by
  refine ⟨fun Ω S T P hP hS hT => ?_, fun Ω M King Bald => ?_,
    ⟨fun w x => w = true ∧ x = true, false, true, by simp, true, by simp, by simp⟩⟩
  · by_contra! h
    obtain ⟨hgap, rfl⟩ := h
    exact hP (presupposed.2.1 S P hgap ((presupposed.1 S P).2 ⟨hS, hT⟩))
  · have h1 : ∀ w, kingBald King Bald w = some true ↔ The (King w) (Bald w) := by
      simp [kingBald]
    have h2 : ∀ w, kingNotBald King Bald w = some true ↔ Narrow (King w) (Bald w) := by
      simp [kingNotBald]
    refine ⟨⟨by simp [NoGap, kingBald], by simp [NoGap, kingNotBald]⟩, h1, h2,
      fun w h => ((h1 w).1 h).exactlyOne, fun w h => ((h2 w).1 h).exactlyOne, fun w hw => ?_⟩
    have h0 : ¬ ExactlyOne (King w) := fun ⟨x, hx, _⟩ => hw x hx
    have f1 : kingBald King Bald w = some false := by
      simpa [kingBald] using fun h : The (King w) (Bald w) => h0 h.exactlyOne
    have f2 : kingNotBald King Bald w = some false := by
      simpa [kingNotBald] using fun h : Narrow (King w) (Bald w) => h0 h.exactlyOne
    have d1 := (deny_true (kingBald King Bald) w).2 f1
    have d2 := (deny_true (kingNotBald King Bald) w).2 f2
    refine ⟨h0, fun h => h0 (h.symm ▸ Set.mem_univ w : w ∈ oneKing King), f1, f2, d1,
      fun h => ?_, fun h => ?_⟩
    · rw [← h, f2] at d1
      cases d1
    · rw [← h, f1] at d2
      cases d2

end Arche.Developments.ThirtyThreePeople.Claim1
