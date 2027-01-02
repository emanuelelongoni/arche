import Arche.Lessons.Astra.AbelianDivisible1.Prufer
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Shared
open Arche.Lessons.Astra.AbelianDivisible1.Prufer
open scoped DirectSum

universe u
abbrev Block (I : Nat.Primes → Type u) (p : Nat.Primes) := I p →₀ ↥(P p.val)
abbrev Blocks (I : Nat.Primes → Type u) := ⨁ p : Nat.Primes, Block I p
abbrev Model (J : Type u) (I : Nat.Primes → Type u) := (J →₀ ℚ) × Blocks I

end Arche.Lessons.Astra.AbelianDivisible2.Shared
