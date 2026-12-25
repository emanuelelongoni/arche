import Arche.Lessons.First.W2Laws.Boolean

set_option autoImplicit false

namespace Arche.Developments.BoxOfGates.Claim1
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean

/-!
Certificate for the claim `m1` of `dev.alg.laws.boolean-operations.box-of-gates`, stated in the section
"What all machines have in common".

`{0,1}` is `Fin 2`, and `lat` is the algebra `{0,1}` with the two operations minimum and maximum and no
constants. `machines n` is the set of its term operations with `n` places, `n ≥ 1`.
-/

/-- The term operations with `n` places built from minimum and maximum. -/
abbrev machines (n : ℕ) : Set (Op (Fin 2) n) := termOps lat n

/-- The claim `m1`. -/
theorem certificate (n : ℕ) :
    (∀ f ∈ machines n,
      -- monotone
      (∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v) ∧
      -- `0` at `(0, …, 0)` and `1` at `(1, …, 1)`
      f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1) ∧
    -- "not", for each of the variables, and the two constants are not among them
    (∀ i : Fin n, (fun x => 1 - x i : Op (Fin 2) n) ∉ machines n) ∧
    (fun _ => 0 : Op (Fin 2) n) ∉ machines n ∧
    (fun _ => 1 : Op (Fin 2) n) ∉ machines n :=
  ⟨fun _ hf => lattice_term hf,
    fun _ h => absurd (lattice_term h).2.1 (show ¬ (1 - 0 : Fin 2) = 0 by decide),
    fun h => absurd (lattice_term h).2.2 (by decide),
    fun h => absurd (lattice_term h).2.1 (by decide)⟩

end Arche.Developments.BoxOfGates.Claim1
