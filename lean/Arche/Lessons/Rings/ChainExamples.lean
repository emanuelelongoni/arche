import Arche.Lessons.Rings.PrincipalChains
import Arche.Lessons.Rings.RankIdeals

namespace Arche.ChainExamples
open IdealChains

theorem finiteAndField (R K : Type*) [Ring R] [Finite R] [Field K] :
    (ACC R ∧ DCC R) ∧ (ACC K ∧ DCC K) :=
  ⟨ExtremalIdeals.finiteRing,ExtremalIdeals.field K⟩

theorem principal (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    (ACC R ∧ (DCC R ↔ IsField R)) ∧ (ACC ℤ ∧ ¬ DCC ℤ) :=
  ⟨PrincipalChains.pid,PrincipalChains.integer⟩

open RankIdeals

theorem patterns :
    (ACC ℚ ∧ DCC ℚ) ∧ (ACC ℤ ∧ ¬ DCC ℤ) ∧
    (¬ ACC (MvPolynomial ℕ ℚ) ∧ ¬ DCC (MvPolynomial ℕ ℚ)) ∧
    (DCC (Module.End ℚ ExampleSpace) ∧ ¬ ACC (Module.End ℚ ExampleSpace)) :=
  ⟨ExtremalIdeals.field ℚ,PrincipalChains.integer,chainFailures ℚ,exampleRing.2⟩

end Arche.ChainExamples
