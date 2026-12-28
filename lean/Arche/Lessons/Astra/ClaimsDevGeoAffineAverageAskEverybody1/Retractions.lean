import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Retractions

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]
  (W : Submodule F V)

def retractions : AffineSubspace F (V →ₗ[F] W) where
  carrier := {p | ∀ w : W, p w = w}
  smul_vsub_vadd_mem' := by
    intro c p q r hp hq hr w
    change ∀ w : W, p w = w at hp
    change ∀ w : W, q w = w at hq
    change ∀ w : W, r w = w at hr
    simp [vsub_eq_sub, vadd_eq_add, hp w, hq w, hr w]

/-- The action on the affine subspace is the restriction of affine maps of
the full Hom space. A fixed retraction gives an invariant direct summand. -/
theorem maps_onto_W (ρ : G →* Module.End F V) (stable : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    (∀ p : V →ₗ[F] W, p ∈ retractions W ↔ ∀ w : W, p w = w) ∧
    (∃ p : V →ₗ[F] W, p ∈ retractions W) ∧
    ∃ T : G → (V →ₗ[F] W) →ᵃ[F] (V →ₗ[F] W),
      (∀ g p v, (T g p v : V) = ρ g (p (ρ g⁻¹ v))) ∧
      (∀ g p, p ∈ retractions W → T g p ∈ retractions W) ∧
      (∀ p, T 1 p = p) ∧ (∀ g h p, T (g*h) p = T g (T h p)) ∧
      ∀ p ∈ retractions W, (∀ g, T g p = p) →
        IsCompl W (LinearMap.ker p) ∧ ∀ g, ∀ v ∈ LinearMap.ker p, ρ g v ∈ LinearMap.ker p := by
  obtain ⟨U, hU⟩ := W.exists_isCompl
  refine ⟨fun _ => Iff.rfl, ⟨W.projectionOnto U hU, Submodule.projectionOnto_apply_left hU⟩, ?_⟩
  let act (g : G) : W →ₗ[F] W := (ρ g).restrict (stable g)
  let t (g : G) : (V →ₗ[F] W) →ₗ[F] (V →ₗ[F] W) :=
    { toFun := fun p => (act g).comp (p.comp (ρ g⁻¹))
      map_add' := by intro p q; ext; simp
      map_smul' := by intro c p; ext; simp }
  let T (g : G) := (t g).toAffineMap
  have formula (g : G) (p : V →ₗ[F] W) (v : V) :
      (T g p v : V) = ρ g (p (ρ g⁻¹ v)) := rfl
  have cancel (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  refine ⟨T, formula, ?_, ?_, ?_, ?_⟩
  · intro g p hp w
    apply Subtype.ext
    rw [formula]
    have h : p (ρ g⁻¹ w) = ⟨ρ g⁻¹ w, stable g⁻¹ w w.property⟩ :=
      hp ⟨_, stable g⁻¹ w w.property⟩
    rw [h]
    exact cancel g w
  · intro p
    ext v
    rw [formula]
    simp
  · intro g h p
    ext v
    simp only [formula, mul_inv_rev, map_mul, mul_apply_eq_comp]
  · intro p hp fixed
    refine ⟨LinearMap.isCompl_of_proj hp, ?_⟩
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have e := formula g p (ρ g v)
    rw [fixed] at e
    have back : ρ g⁻¹ (ρ g v) = v := by simpa using cancel g⁻¹ v
    rw [back, hv, Submodule.coe_zero, map_zero] at e
    exact Subtype.ext e

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Retractions
