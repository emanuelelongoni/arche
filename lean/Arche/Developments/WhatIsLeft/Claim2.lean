import Arche.Developments.AllOrNone.Claim1
import Arche.Lessons.First.W7Embeddings.EgCount
import Arche.Lessons.First.W7Symmetry.FalseLargerBase

set_option autoImplicit false

namespace Arche.Developments.WhatIsLeft.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.symmetry.larger-base.what-is-left`, stated in the section
"Without enough symmetry".

All fields are fields of complex numbers. `ℚ⟮x⟯` is `ℚ(x)`, `⊥` is the field `ℚ` inside `ℂ`, and
`Module.finrank` is the degree. The field `LE`, as an extension of `E`, is `adjoin E L`.
-/

open IntermediateField Arche.Lessons.First
open W7Symmetry

/-- The claim `m2`. -/
theorem certificate :
    -- there is exactly one real number `c` with `c³ = 2`
    (∃! c : ℝ, c ^ 3 = 2) ∧
    ∀ (c : ℝ) (ω : ℂ), c ^ 3 = 2 → ω = Complex.exp (2 * Real.pi * Complex.I / 3) →
    ∀ L E : IntermediateField ℚ ℂ, L = ℚ⟮ω * c⟯ → E = ℚ⟮(c : ℂ)⟯ →
      -- `L ∩ E = ℚ` and `[L : ℚ] = 3`
      L ⊓ E = ⊥ ∧ Module.finrank ℚ L = 3 ∧
      -- `adjoin E L` is the smallest field that contains `L` and `E`
      (adjoin E (L : Set ℂ)).restrictScalars ℚ = L ⊔ E ∧
      -- `[LE : E] = 2`, and this does not divide `[L : ℚ]`
      Module.finrank E (adjoin E (L : Set ℂ)) = 2 ∧
      ¬ Module.finrank E (adjoin E (L : Set ℂ)) ∣ Module.finrank ℚ L := by
  have h0 := W7Extensions.CubeRoots.root_cube
  have uniq (x : ℝ) (hx : x ^ 3 = 2) : x = W7Extensions.CubeRoots.root :=
    W7Embeddings.EgCount.real_unique hx h0
  refine ⟨⟨_, h0, uniq⟩, ?_⟩
  rintro c ω hc rfl L E rfl rfl
  obtain rfl := uniq c hc
  obtain ⟨⟨-, -, h3, h2, hd⟩, -⟩ := FalseLargerBase.witness.{0, 0}
  refine ⟨?_, h3, ?_, h2, hd⟩
  · exact AllOrNone.Claim1.common W7Embeddings.NormalLattice.ωc_cube
      W7Embeddings.NormalLattice.c_cube (Ne.symm AllOrNone.Claim1.distinct.1)
  · rw [restrictScalars_adjoin, adjoin_union, adjoin_self, adjoin_self, sup_comm]

end Arche.Developments.WhatIsLeft.Claim2
