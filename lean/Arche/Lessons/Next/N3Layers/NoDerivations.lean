import Arche.Lessons.Next.N3Layers.FirstOrder
import Arche.Lessons.Next.N3Layers.SharedPowers

/-!
# Separable extensions have no derivations
-/

open Module Polynomial IntermediateField

namespace Arche.Lessons.Next.N3Layers.NoDerivations

open Arche.Lessons.MissingAlgebra.Descent.Derivations SharedPowers

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Statement 1 implies statement 2. -/
theorem step1 [Algebra.IsSeparable K L] (D : Derivation K L L) : D = 0 :=
  Derivation.ext fun a => FirstOrder.partB (Algebra.IsSeparable.isSeparable K a)
    ((FirstOrder.isDer_iff (M := K) D).2 ⟨D, rfl⟩)

variable (p : ℕ) [hp : Fact p.Prime] [CharP L p] [FiniteDimensional K L]

/-- Statement 2 implies statement 3: derivations over `M = K L^p` are derivations over `K`. -/
theorem step2 (h : ∀ D : Derivation K L L, D = 0) : layer K L p = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨m, rfl⟩ := ((derivations (powers_layer (K := K) (L := L) p)).2.2 x).2 fun D =>
    DFunLike.congr_fun (h (D.restrictScalars K)) x
  exact m.2

/-- Statement 3 implies statement 1: `L = K L^q` for all `q`, and `L^q ⊆ S` for a large `q`. -/
theorem step3 (h : layer K L p = ⊤) : Algebra.IsSeparable K L := by
  obtain ⟨k, hk⟩ := all_separable (K := K) (L := L) p
  have hq : layer K L (p ^ k) = ⊤ := by
    simpa using repeated p (⊥ : IntermediateField K L) (by simpa using h) k
  have hS : layer K L (p ^ k) ≤ separableClosure K L := adjoin_le_iff.2 (by
    rintro _ ⟨x, rfl⟩
    exact hk x)
  exact ⟨fun x => mem_separableClosure_iff.1 (hS (hq ▸ mem_top))⟩

/-- `fld.layers.no-derivations.proof`. For a finite extension of characteristic `p`, separable, no
derivation except `0`, and `K L^p = L` are equivalent. -/
theorem no_derivations (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (p : ℕ) [Fact p.Prime] [CharP L p] :
    List.TFAE [Algebra.IsSeparable K L, ∀ D : Derivation K L L, D = 0,
      adjoin K (Set.range fun x : L => x ^ p) = ⊤] := by
  tfae_have 1 → 2 := fun _ => step1
  tfae_have 2 → 3 := step2 p
  tfae_have 3 → 1 := step3 p
  tfae_finish

end Arche.Lessons.Next.N3Layers.NoDerivations
