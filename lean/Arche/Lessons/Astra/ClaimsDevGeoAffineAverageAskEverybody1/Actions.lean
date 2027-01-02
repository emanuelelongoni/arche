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

variable (G F)

/-- The affine hyperplane of normalized weights. -/
def E : AffineSubspace F (G → F) where
  carrier := {w | ∑ g, w g = 1}
  smul_vsub_vadd_mem' := by
    intro c p q r hp hq hr
    change ∑ g, (c * (p g - q g) + r g) = 1
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,
      show ∑ g, p g = 1 from hp, show ∑ g, q g = 1 from hq, show ∑ g, r g = 1 from hr]
    simp

instance inhabitedWeights : Nonempty (E G F) := by
  classical
  refine ⟨⟨fun g => if g = 1 then 1 else 0, ?_⟩⟩
  change (∑ g : G, if g = 1 then (1 : F) else 0) = 1
  simp

private def permute (h : G) : (G → F) →ₗ[F] (G → F) where
  toFun w g := w (h⁻¹ * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shift (h : G) : (E G F) →ᵃ[F] (E G F) :=
  (permute G F h).toAffineMap.restrict (by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := AffineSubspace.mem_map.mp hy
    change (∑ g, c (h⁻¹ * g)) = 1
    exact (Equiv.sum_comp (Equiv.mulLeft h⁻¹) c).trans hc)

private theorem shiftLaws : Laws (shift G F) := by
  constructor
  · intro x
    apply Subtype.ext
    funext g
    change x.val (1⁻¹ * g) = x.val g
    simp
  · intro h k x
    apply Subtype.ext
    funext g
    change x.val ((h*k)⁻¹ * g) = x.val (k⁻¹ * (h⁻¹ * g))
    simp [mul_assoc]

private theorem fixed : (∃ c : E G F, ∀ h, shift G F h c = c) ↔ (Fintype.card G : F) ≠ 0 := by
  constructor
  · rintro ⟨c,hc⟩ hz
    have e (g : G) : c.val g = c.val 1 := by
      have h : c.val (g⁻¹ * g) = c.val g := congrFun (congrArg Subtype.val (hc g)) g
      simpa using h.symm
    have h : ∑ g, c.val g = 1 := c.property
    simp [e, nsmul_eq_mul, hz] at h
  · intro h
    exact ⟨⟨fun _ => (Fintype.card G : F)⁻¹, total h⟩, fun _ => rfl⟩

theorem weights :
    Laws (shift G F) ∧
    (∀ (h : G) (c : E G F) (g : G), (shift G F h c).val g = c.val (h⁻¹ * g)) ∧
    ((∃ c : E G F, ∀ h, shift G F h c = c) ↔ (Fintype.card G : F) ≠ 0) ∧
    (∀ (V X : Type*) [AddCommGroup V] [Module F V] [AddTorsor V X]
      (a : G → X →ᵃ[F] X), Laws a → ∀ x : X, ∃ f : E G F →ᵃ[F] X,
      (∀ c, f c = univ.affineCombination F (fun g => a g x) c.val) ∧
      (∀ h c, f (shift G F h c) = a h (f c))) ∧
    ((∀ (V X : Type (max u v)) [AddCommGroup V] [Module F V] [AddTorsor V X]
      (a : G → X →ᵃ[F] X), Laws a → ∃ x, ∀ g, a g x = x) ↔ (Fintype.card G : F) ≠ 0) := by
  refine ⟨shiftLaws G F, fun _ _ _ => rfl, fixed G F, ?_, ?_⟩
  · intro V X _ _ _ a ha x
    refine ⟨(univ.affineCombination F (fun g => a g x)).comp (E G F).subtype, fun _ => rfl, ?_⟩
    intro h c
    exact (relabel a ha x h c.val c.property).symm
  · constructor
    · intro h
      exact (fixed G F).mp (h (E G F).direction (E G F) (shift G F) (shiftLaws G F))
    · intro hn V X _ _ _ a ha
      let x : X := Classical.arbitrary X
      exact ⟨_, average a ha hn x⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Actions
