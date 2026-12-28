import Arche.Lessons.MachinesAndEquations.ListableDiophantine

namespace Arche.Lessons.Astra.ClaimsDiophantine1.TwoMachines

open Arche.Lessons.MachinesAndEquations.ListableDiophantine
open Arche.Lessons.MachinesAndEquations.Shared
open Arche.Lessons.Undecidable.Listable Arche.Lessons.Undecidable.Halting

def solvable (P : Pol) := ∃ v : ℕ → ℕ, eval P (fun i => (v i : ℤ)) = 0

/-- Encode diagonal halting by a computably varying equation. The extra
square sets the distinguished variable to the desired input. -/
lemma reduction : ∃ f : ℕ → Pol, Computable f ∧ ∀ x, K x ↔ solvable (f x) := by
  obtain ⟨P, hP⟩ := dioph_given (listed_dioph haltListed.1)
  have pol : IsPol fun v => eval P v * eval P v + v 0 * v 0 :=
    ((IsPol.mk P).mul (IsPol.mk P)).add ((IsPol.var 0).mul (IsPol.var 0))
  obtain ⟨F, hF⟩ := pol
  obtain ⟨G, hG⟩ := (IsPol.const (-2)).mul (IsPol.var 0)
  refine ⟨shifted F G, shifted_computable F G, fun x => (square_iff hP x).trans ?_⟩
  refine exists_congr fun w => ?_
  rw [eval_shifted, hF, hG]
  constructor <;> intro h <;> linear_combination h

/-- A proof checker accepts (P,t) when t certifies that P has no solution.
If this were sound and complete, searching for proofs would list the
complement of diagonal halting. -/
theorem certificate : (¬ ComputablePred solvable) ∧
    ∀ test : Pol × ℕ → Prop, ComputablePred test →
      (∀ P t, test (P,t) → ¬solvable P) →
      ∃ P, ¬solvable P ∧ ∀ t, ¬test (P,t) := by
  obtain ⟨f,hf,h⟩ := reduction
  refine ⟨fun d => diagonal (pull f hf h d), ?_⟩
  intro test ht sound
  by_contra no
  apply haltListed.2
  apply listProjection
  refine ⟨fun p => test (f p.1,p.2),
    pull (fun p : ℕ × ℕ => (f p.1,p.2)) ((hf.comp Computable.fst).pair Computable.snd)
      (fun _ => Iff.rfl) ht, fun x => ?_⟩
  constructor
  · intro hn
    by_contra! nt
    exact no ⟨f x, mt (h x).mpr hn, nt⟩
  · rintro ⟨t,htest⟩ hk
    exact sound _ _ htest ((h x).mp hk)

end Arche.Lessons.Astra.ClaimsDiophantine1.TwoMachines
