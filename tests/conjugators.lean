import Arche

open Arche.Lessons.Cosets.NormalSubgroups Subgroup
open scoped Cardinal

-- Unfold the private abbreviations at the boundary. The subgroup, map,
-- direction and failed inverse test are part of the type being checked.
example :
    let t : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.constVAdd ℚ ℚ (1 : ℚ)
    let g : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))
    let H := zpowers t
    let J := H.map (MulAut.conj g).toMonoidHom
    J < H ∧ g * t * g⁻¹ = t ^ (2 : ℤ) ∧ g⁻¹ * t * g ∉ H ∧
      Cardinal.mk H = ℵ₀ ∧ Cardinal.mk J = ℵ₀ :=
  rationalAffineConjugationProperWithEqualCountableCardinality

variable {G : Type*} [Group G]

example (S : Set G) (inside : ∀ x : G, (fun h => x * h * x⁻¹) '' S ⊆ S)
    (g : G) : (fun h => g * h * g⁻¹) '' S = S :=
  exercise04BothContainments S inside g

example (H : Subgroup G) [Finite H] (g : G)
    (inside : (fun h => g * h * g⁻¹) '' (H : Set G) ⊆ H) :
    (fun h => g * h * g⁻¹) '' (H : Set G) = H :=
  finiteConjugateInclusionGivesEquality H g inside

-- The revised argument cannot be cited for a single conjugator.
#guard_msgs (drop info) in
#check_failure (@exercise04BothContainments G _ : ∀ S : Set G,
  ∀ g : G, (fun h => g * h * g⁻¹) '' S ⊆ S → (fun h => g * h * g⁻¹) '' S = S)

#print axioms rationalAffineConjugationProperWithEqualCountableCardinality
#print axioms exercise04BothContainments
#print axioms finiteConjugateInclusionGivesEquality
