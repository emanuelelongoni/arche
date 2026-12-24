import Mathlib

namespace Arche.Lessons.Automata.Determinise

variable {A Q : Type} (M : NFA A Q)

lemma endpoints (w : List A) (S : Set Q) (q : Q) :
    q ∈ M.toDFA.evalFrom S w ↔ ∃ p ∈ S, Nonempty (M.Path p q w) := by
  induction w generalizing S with
  | nil =>
    constructor
    · exact fun h => ⟨q, h, ⟨.nil q⟩⟩
    · rintro ⟨p,h,⟨t⟩⟩
      cases t
      exact h
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨r, hr, ⟨t⟩⟩
      obtain ⟨p,h,e⟩ := M.mem_stepSet.mp hr
      exact ⟨p,h,⟨.cons r p q a w e t⟩⟩
    · rintro ⟨p,h,⟨t⟩⟩
      cases t with
      | cons r _ _ _ _ e t => exact ⟨r,M.mem_stepSet.mpr ⟨p,h,e⟩,⟨t⟩⟩

/-- logic.automata.determinise.proof. Count all subsets, including unreachable ones. -/
theorem cert [Fintype Q] :
    Nat.card (Set Q) ≤ 2 ^ Fintype.card Q ∧
    ∀ w, w ∈ M.toDFA.accepts ↔ ∃ p ∈ M.start, ∃ q ∈ M.accept, Nonempty (M.Path p q w) := by
  classical
  constructor
  · simp [Nat.card_eq_fintype_card]
  intro w
  change (∃ q ∈ M.toDFA.evalFrom M.start w, q ∈ M.accept) ↔ _
  simp only [endpoints]
  aesop

end Arche.Lessons.Automata.Determinise
