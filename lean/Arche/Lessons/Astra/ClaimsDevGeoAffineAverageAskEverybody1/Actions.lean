import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Actions

open Finset
noncomputable section

universe u v
variable {G : Type u} [Group G] [Fintype G] {F : Type v} [Field F]
variable {V X : Type*} [AddCommGroup V] [Module F V] [AddTorsor V X]

def Laws (a : G → X →ᵃ[F] X) : Prop :=
  (∀ x, a 1 x = x) ∧ ∀ h g x, a (h*g) x = a h (a g x)

/-- Apply h to a weighted orbit and relabel hg as the new index. -/
private theorem relabel (a : G → X →ᵃ[F] X) (ha : Laws a) (x : X) (h : G)
    (w : G → F) (hw : ∑ g, w g = 1) :
    a h (univ.affineCombination F (fun g => a g x) w) =
    univ.affineCombination F (fun g => a g x) (fun g => w (h⁻¹*g)) := by
  rw [univ.map_affineCombination _ _ hw]
  have e := univ.affineCombination_map (Equiv.mulLeft h).toEmbedding
    (fun g => w (h⁻¹*g)) (fun g => a g x)
  rw [map_univ_equiv] at e
  simpa [Function.comp_def, ha.2] using e.symm

omit [Group G] in
private theorem total (h : (Fintype.card G : F) ≠ 0) :
    (∑ _ : G, (Fintype.card G : F)⁻¹) = 1 := by
  simp [nsmul_eq_mul, h]

/-- Every orbit average is fixed, without an origin or dimension hypothesis. -/
theorem average (a : G → X →ᵃ[F] X) (ha : Laws a) (h : (Fintype.card G : F) ≠ 0)
    (x : X) (g : G) :
    a g (univ.affineCombination F (fun i => a i x) (fun _ => (Fintype.card G : F)⁻¹)) =
      univ.affineCombination F (fun i => a i x) (fun _ => (Fintype.card G : F)⁻¹) :=
  relabel a ha x g _ (total h)

end
end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Actions
