import Arche.Lessons.First.G1Affine.Meet
import Mathlib.LinearAlgebra.Quotient.Defs

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.affine.meet.when-flats-meet`, stated in the section "One
point, moved along a subspace". `flat P W` is the flat `P + W`, defined in the certificate of
`geo.affine.meet`.
-/

open Arche.Lessons.First.G1Affine.Meet
open scoped Pointwise

/-- The claim `m2`. -/
theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    -- a flat `P + W` of an affine space
    (∀ (X : Type*) [AddTorsor V X] (P : X) (W : Submodule K V),
      -- each of its points is a name of it
      (∀ Q ∈ flat P W, flat P W = flat Q W) ∧
      -- its direction is the set of all differences `R - Q` of its points
      (W : Set V) = {v | ∃ Q ∈ flat P W, ∃ R ∈ flat P W, v = R -ᵥ Q}) ∧
    -- in a vector space the flat is the coset of `W` by `P`: the set of all sums `P + w`, and the set
    -- of the vectors with the same class as `P` in the quotient by `W`
    ∀ (P : V) (W : Submodule K V), flat P W = P +ᵥ (W : Set V) ∧
      flat P W = {x | (Submodule.Quotient.mk x : V ⧸ W) = Submodule.Quotient.mk P} := by
  refine ⟨fun X _ P W => ⟨fun Q hQ => flat_eq_of_mem hQ, ?_⟩, fun P W => ⟨?_, ?_⟩⟩
  · ext v
    constructor
    · exact fun hv => ⟨P, self_mem_flat P W, v +ᵥ P, ⟨v, hv, rfl⟩, (vadd_vsub v P).symm⟩
    · rintro ⟨Q, hQ, R, hR, rfl⟩
      exact vsub_mem hQ hR
  · ext x
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, add_comm P w⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, add_comm P w⟩
  · ext x
    rw [mem_flat, Set.mem_ofPred_eq, Submodule.Quotient.eq, vsub_eq_sub]

end Arche.Developments.WhenFlatsMeet.Claim2
