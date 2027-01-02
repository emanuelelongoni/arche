import Arche.Lessons.Next.N13Procedures.Exceptions

namespace Arche.Lessons.Next.N13Procedures.SingleQuestion
open Arche.Lessons.Undecidable.Universal Arche.Lessons.Undecidable.Halting
open Reducible Exceptions

/-- The program with the number `p` gives, on the input `e`, the right answer to the question
whether `φ e e` is defined: `1` for yes and `0` for no. -/
def Right (p e : ℕ) : Prop := (K e ∧ φ p e = Part.some 1) ∨ (¬ K e ∧ φ p e = Part.some 0)

/-- The programs that print one constant whatever the input is. -/
theorem constant (a : ℕ) : ∃ p, ∀ x, φ p x = Part.some a := by
  obtain ⟨p, hp⟩ := indexOfPart (Computable.const (α := ℕ) a).partrec
  exact ⟨p, fun x => congrFun hp x⟩

/-- Finitely many questions: a total computable function that is right for all `e ≤ N`. -/
theorem right_up_to (N : ℕ) : DecSet ({e | K e} ∩ {e | e ≤ N}) ∧
    ∃ f : ℕ → ℕ, Computable f ∧ ∃ p, (∀ x, φ p x = Part.some (f x)) ∧ ∀ e ≤ N, Right p e := by
  have hd : DecSet ({e | K e} ∩ {e | e ≤ N}) :=
    finite_set ((Set.finite_Iic N).subset fun e he => he.2)
  refine ⟨hd, ?_⟩
  obtain ⟨f, hf, h1, h0⟩ := decSet_iff_indicator.mp hd
  obtain ⟨p, hp⟩ := indexOfPart hf.partrec
  have hp' : ∀ x, φ p x = Part.some (f x) := fun x => congrFun hp x
  refine ⟨f, hf, p, hp', fun e he => ?_⟩
  by_cases hk : K e
  · exact Or.inl ⟨hk, by rw [hp', h1 e ⟨hk, he⟩]⟩
  · exact Or.inr ⟨hk, by rw [hp', h0 e fun h => hk h.1]⟩

/-- No program is right for all `e`. -/
theorem not_all : ¬ ∃ p, ∀ e, Right p e := by
  rintro ⟨p, hp⟩
  have hdom : ∀ e, (φ p e).Dom := fun e => by
    rcases hp e with h | h <;> rw [h.2] <;> trivial
  have hf : Computable fun e => (φ p e).get (hdom e) :=
    (universal.comp (Computable.const p) Computable.id).of_eq fun e =>
      (Part.some_get (hdom e)).symm
  refine diagonal (decSet_iff_indicator (S := {e | K e}) |>.mpr ⟨_, hf, fun e he => ?_, fun e he => ?_⟩)
  · rcases hp e with h | h
    · simp [h.2]
    · exact absurd he h.1
  · rcases hp e with h | h
    · exact absurd h.1 he
    · simp [h.2]

/-- logic.procedures.false-single.witness. The claim is false: for each `e` one of the two constant
programs is right. For every `N` some total program is right up to `N`, and none is right up to `N`
for every `N`. -/
theorem false_single :
    (¬ ∃ e, ∀ p, ¬ Right p e) ∧
    (∃ yes no, (∀ x, φ yes x = Part.some 1) ∧ (∀ x, φ no x = Part.some 0) ∧
      ∀ e, Right yes e ∨ Right no e) ∧
    (∀ N, DecSet ({e | K e} ∩ {e | e ≤ N}) ∧
      ∃ f : ℕ → ℕ, Computable f ∧ ∃ p, (∀ x, φ p x = Part.some (f x)) ∧ ∀ e ≤ N, Right p e) ∧
    (¬ ∃ p, ∀ e, Right p e) ∧ ¬ ∃ p, ∀ N, ∀ e ≤ N, Right p e := by
  obtain ⟨yes, hy⟩ := constant 1
  obtain ⟨no, hn⟩ := constant 0
  have two : ∀ e, Right yes e ∨ Right no e := fun e => by
    by_cases hk : K e
    · exact Or.inl (Or.inl ⟨hk, hy e⟩)
    · exact Or.inr (Or.inr ⟨hk, hn e⟩)
  refine ⟨?_, ⟨yes, no, hy, hn, two⟩, right_up_to, not_all, ?_⟩
  · rintro ⟨e, he⟩
    exact (two e).elim (he yes) (he no)
  · rintro ⟨p, hp⟩
    exact not_all ⟨p, fun e => hp e e le_rfl⟩

end Arche.Lessons.Next.N13Procedures.SingleQuestion
