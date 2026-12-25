import Arche.Lessons.GroupProofs.ProductsSemidirect2.HolomorphNormaliser

/-!
The holomorph of a complete group is the direct product of the left and the right translations.
The notation is that of `HolomorphNormaliser`; `holTwoTranslations G` is
`Ψ(g, h) = λ(g) ρ(h) : x ↦ g x h⁻¹`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.CompleteTranslations

open Arche.Lessons.Products.Holomorph HolomorphNormaliser
open scoped Pointwise

variable (G : Type*) [Group G]

local notation "lam" => holLeftTranslation G
local notation "rho" => holRightTranslation G
local notation "L" => HolLeftTranslations G
local notation "R" => HolRightTranslations G
local notation "Θ" => holAffineRepresentation G
local notation "Ψ" => holTwoTranslations G

/-- `G` is complete: the centre is trivial and every automorphism is inner. -/
structure IsComplete (G : Type*) [Group G] : Prop where
  centre : Subgroup.center G = ⊥
  inner : ∀ a : MulAut G, ∃ g : G, MulAut.conj g = a

variable {G}

/-- The kernel of `Ψ` is `{(z, z) : z ∈ Z(G)}`, which is trivial. -/
theorem psi_injective (centre : Subgroup.center G = ⊥) : Function.Injective Ψ := by
  rw [← MonoidHom.ker_eq_bot_iff, holTwoTranslationsKernel]
  refine eq_bot_iff.2 ?_
  rintro ⟨g, h⟩ ⟨e, hz⟩
  rw [centre, Subgroup.mem_bot] at hz
  exact Subgroup.mem_bot.2 (Prod.ext hz (e.symm.trans hz))

/-- `LR = L Inn(G) = L Aut(G) = N`. -/
theorem psi_range (inner : ∀ a : MulAut G, ∃ g : G, MulAut.conj g = a) :
    (Ψ).range = normaliser L := by
  rw [← range_theta]
  ext σ
  constructor
  · rintro ⟨⟨g, h⟩, rfl⟩
    exact ⟨_, (holTwoTranslationsLeftInner G g h).symm⟩
  · rintro ⟨⟨g, a⟩, rfl⟩
    obtain ⟨h, rfl⟩ := inner a
    exact ⟨(g * h, h), by rw [holTwoTranslationsLeftInner, mul_inv_cancel_right]⟩

variable (G)

/-- The two parts of the theorem. -/
structure Statement : Prop where
  /-- `Ψ` is an isomorphism from `G × G` onto the normaliser of `L`. -/
  psi : ∃ e : G × G ≃* normaliser L, ∀ g h, (e (g, h) : Equiv.Perm G) = lam g * rho h
  /-- The normaliser is the internal direct product of `L` and `R`. -/
  left_normal : L ≤ normaliser L ∧ ((L).subgroupOf (normaliser L)).Normal
  right_normal : R ≤ normaliser L ∧ ((R).subgroupOf (normaliser L)).Normal
  mul_eq : (L : Set (Equiv.Perm G)) * (R : Set (Equiv.Perm G)) = normaliser L
  inf_eq : L ⊓ R = ⊥
  /-- `(g, h) ↦ (g h⁻¹, c_h)` is an isomorphism onto the holomorph. -/
  pairs : ∃ e : G × G ≃* HolomorphGroup G, ∀ g h, e (g, h) = ⟨g * h⁻¹, MulAut.conj h⟩

/-- Certifies `grp.products.holomorph-of-complete-group.proof-left-times-right`. -/
theorem leftTimesRight (complete : IsComplete G) : Statement G := by
  have hr := psi_range complete.inner
  let e : G × G ≃* normaliser L :=
    (MonoidHom.ofInjective (psi_injective complete.centre)).trans (MulEquiv.subgroupCongr hr)
  have he (p : G × G) : (e p : Equiv.Perm G) = Ψ p := rfl
  let t : HolomorphGroup G ≃* normaliser L :=
    (MonoidHom.ofInjective (fixTheIdentityThenReadOff G).theta_injective).trans
      (MulEquiv.subgroupCongr (range_theta G))
  have ht (u : HolomorphGroup G) : (t u : Equiv.Perm G) = Θ u := rfl
  refine ⟨⟨e, fun _ _ => rfl⟩, ⟨Subgroup.le_normalizer, inferInstance⟩, ⟨?_, ?_⟩, ?_, ?_,
    ⟨e.trans t.symm, fun g h => ?_⟩⟩
  · rw [← normaliser_eq]; exact Subgroup.le_normalizer
  · rw [← normaliser_eq]; infer_instance
  · rw [← hr]
    ext σ
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
      exact ⟨(g, h), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩
  · refine eq_bot_iff.2 ?_
    rintro _ ⟨⟨g, rfl⟩, ⟨h, eq⟩⟩
    have : Ψ (g, 1) = Ψ (1, h) := by
      change lam g * rho 1 = lam 1 * rho h
      rw [map_one, map_one, mul_one, one_mul, eq]
    have g1 : g = 1 := congrArg Prod.fst (psi_injective complete.centre this)
    rw [g1, map_one]; exact one_mem _
  · refine t.symm_apply_eq.2 (Subtype.ext ?_)
    exact (he _).trans ((holTwoTranslationsLeftInner G g h).trans (ht _).symm)

end Arche.Lessons.GroupProofs.ProductsSemidirect2.CompleteTranslations
