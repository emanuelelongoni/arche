import Mathlib

namespace Arche.Lessons.Undecidable.Tarski

variable {Sentence : Type*} (F : ℕ → ℕ → Sentence) (TrueOf : Sentence → Prop)

def Expressible (S : Set ℕ) := ∃ i, ∀ n, TrueOf (F i n) ↔ n ∈ S

/-- logic.diagonal.tarski.proof. Complement the diagonal preimage and evaluate at its index. -/
theorem certificate (code : Sentence → ℕ) (inj : Function.Injective code)
    (neg : ∀ S, Expressible F TrueOf S → Expressible F TrueOf Sᶜ)
    (diag : ∀ S, Expressible F TrueOf S →
      Expressible F TrueOf {n | code (F n n) ∈ S}) :
    ¬ Expressible F TrueOf (code '' {s | TrueOf s}) := by
  intro truth
  obtain ⟨k,hk⟩ := neg _ (diag _ truth)
  have liar : TrueOf (F k k) ↔ ¬ TrueOf (F k k) := by
    simpa [Set.mem_image, inj.eq_iff] using hk k
  exact iff_not_self liar

end Arche.Lessons.Undecidable.Tarski
