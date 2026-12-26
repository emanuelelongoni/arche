import Arche.Lessons.Undecidable.Listable

namespace Arche.Lessons.Next.N13Procedures.Reducible
open Arche.Lessons.Undecidable.Halting

/-- logic.procedures.reducible. The total computable function `h` reduces `S` to `R`. -/
def ReducibleBy (h : ℕ → ℕ) (S R : Set ℕ) : Prop :=
  Computable h ∧ ∀ x, x ∈ S ↔ h x ∈ R

set_option linter.dupNamespace false in
/-- logic.procedures.reducible. `S` is reducible to `R`. -/
def Reducible (S R : Set ℕ) : Prop := ∃ h : ℕ → ℕ, ReducibleBy h S R

/-- logic.procedures.reducible, the example: the even numbers are reducible to the odd numbers. -/
theorem even_odd : ReducibleBy (fun x => x + 1) {x | Even x} {x | Odd x} :=
  ⟨Primrec.succ.to_comp, fun x => by simp [Nat.odd_add_one]⟩

/-- A set is decidable exactly if a computable function to `Bool` says yes on it. -/
theorem decSet_iff {S : Set ℕ} :
    DecSet S ↔ ∃ c : ℕ → Bool, Computable c ∧ ∀ x, x ∈ S ↔ c x = true := by
  constructor
  · intro h
    obtain ⟨c, hc, e⟩ := ComputablePred.computable_iff.mp h
    exact ⟨c, hc, fun x => iff_of_eq (congrFun e x)⟩
  · rintro ⟨c, hc, e⟩
    exact ComputablePred.computable_iff.mpr ⟨c, hc, funext fun x => propext (e x)⟩

/-- The definition of decidable in the prose: the function that is `1` on `S` and `0` outside `S`
is computable. -/
theorem decSet_iff_indicator {S : Set ℕ} :
    DecSet S ↔ ∃ f : ℕ → ℕ, Computable f ∧ (∀ x ∈ S, f x = 1) ∧ ∀ x ∉ S, f x = 0 := by
  classical
  constructor
  · intro h
    refine ⟨fun x => if x ∈ S then 1 else 0, ComputablePred.ite (Computable.const 1)
      (Computable.const 0) (show ComputablePred (· ∈ S) from h), ?_, ?_⟩
    · intro x hx; simp [hx]
    · intro x hx; simp [hx]
  · rintro ⟨f, hf, h1, h0⟩
    refine decSet_iff.mpr ⟨fun x => decide (f x = 1),
      Primrec.eq.decide.to_comp.comp hf (Computable.const 1), fun x => ?_⟩
    by_cases hx : x ∈ S
    · simp [hx, h1 x hx]
    · simp [hx, h0 x hx]

end Arche.Lessons.Next.N13Procedures.Reducible
