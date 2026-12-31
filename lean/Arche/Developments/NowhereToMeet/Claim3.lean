import Arche.Developments.NowhereToMeet.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.near.nested.nowhere-to-meet`, stated in the section
"No gap in the wall". `Metric.infDist v W` is the distance of `v` from `W`, the greatest lower
bound of the distances of `v` from the points of `W`.
-/

namespace Arche.Developments.NowhereToMeet.Claim3

open Metric

/-- The claim `m3`, for real scalars and for every normed field with its absolute value. -/
theorem certificate {K V : Type*} [NormedField K] [NormedAddCommGroup V] [NormedSpace K V] {n : ℕ}
    (b : Module.Basis (Fin n) K V) (i : Fin n) (t : Fin n → K) :
    -- the distance of `t₁b₁ + ⋯ + tₙbₙ` from the span of the others is `|tᵢ|` times that of `bᵢ`
    infDist (∑ j, t j • b j) (Submodule.span K (b '' {j | j ≠ i}) : Submodule K V) =
      ‖t i‖ * infDist (b i) (Submodule.span K (b '' {j | j ≠ i}) : Submodule K V) ∧
    -- and it is at most the length
    infDist (∑ j, t j • b j) (Submodule.span K (b '' {j | j ≠ i}) : Submodule K V) ≤
      ‖∑ j, t j • b j‖ := by
  have e : Submodule.span K (b '' {j | j ≠ i}) = wall b i := by
    rw [wall, Set.range_comp, Subtype.range_coe_subtype]
  rw [e]
  exact ⟨height b i t, height_le b i _⟩

end Arche.Developments.NowhereToMeet.Claim3
