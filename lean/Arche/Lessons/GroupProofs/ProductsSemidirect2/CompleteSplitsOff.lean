import Arche.Lessons.GroupProofs.ProductsSemidirect2.CompleteTranslations

/-!
A complete normal subgroup is a direct factor, applied to the copy of `G` in `Hol(G)`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.CompleteSplitsOff

open Arche.Lessons.Products.Holomorph CompleteTranslations
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.GroupProofs.ProductsSemidirect1.RegularCentraliser
open scoped Pointwise

/-- The property of being complete passes along an isomorphism. -/
theorem transfer {G M : Type*} [Group G] [Group M] (e : G ≃* M) (h : IsComplete G) :
    IsComplete M where
  centre := by
    refine eq_bot_iff.2 fun m hm => ?_
    have : e.symm m ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun x => e.injective (by
      rw [map_mul, map_mul, e.apply_symm_apply]; exact Subgroup.mem_center_iff.1 hm (e x))
    rw [h.centre, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.2 (e.symm.map_eq_one_iff.1 this)
  inner a := by
    obtain ⟨g, hg⟩ := h.inner ((e.trans a).trans e.symm)
    refine ⟨e g, MulEquiv.ext fun m => ?_⟩
    have := congrArg e (DFunLike.congr_fun hg (e.symm m))
    change e (g * e.symm m * g⁻¹) = e (e.symm (a (e (e.symm m)))) at this
    rwa [map_mul, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply] at this

section General

variable {H : Type*} [Group H] (M : Subgroup H) [M.Normal]

/-- The general fact behind the proof: a complete normal subgroup `M` of any group `H` is a direct
factor, and the other factor is its centraliser. -/
theorem complete_normal_splits (h : IsComplete M) :
    (Subgroup.centralizer (M : Set H)).Normal ∧
    (M : Set H) * (Subgroup.centralizer (M : Set H) : Set H) = Set.univ ∧
    M ⊓ Subgroup.centralizer (M : Set H) = ⊥ :=
  ⟨holCompleteSubgroupCentralizerNormal M,
    (internalFactorisesIffFullProduct M _).1 (holCompleteSubgroupFactors M h.inner),
    holCompleteSubgroupInterCentralizer M h.centre⟩

end General

variable (G : Type*) [Group G]

/-- The copy of `G` in `Hol(G)`. -/
abbrev base : Subgroup (HolomorphGroup G) := (SemidirectProduct.inl : G →* HolomorphGroup G).range

local notation "C" => Subgroup.centralizer (base G : Set (HolomorphGroup G))
local notation "Θ" => holAffineRepresentation G

noncomputable def baseIso : G ≃* base G := MonoidHom.ofInjective SemidirectProduct.inl_injective

instance base_normal : (base G).Normal := by
  rw [base, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance

/-- `Hol(G) / Ĝ ≅ Aut(G)`. -/
noncomputable def quotientIso : HolomorphGroup G ⧸ base G ≃* MulAut G :=
  (QuotientGroup.quotientMulEquivOfEq SemidirectProduct.range_inl_eq_ker_rightHom).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective)

variable {G} in
/-- `G = G / Z(G) ≅ Inn(G) = Aut(G)` for a complete group. -/
noncomputable def innerIso (h : IsComplete G) : G ≃* MulAut G :=
  MulEquiv.ofBijective MulAut.conj ⟨by
    rw [← MonoidHom.ker_eq_bot_iff, ← h.centre]
    refine le_antisymm (fun g hg => Subgroup.mem_center_iff.2 fun x => ?_) (by simp [h.centre])
    exact (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (MonoidHom.mem_ker.1 hg) x)).symm, h.inner⟩

/-- Certifies
`grp.products.holomorph-of-complete-group.proof-a-complete-normal-subgroup-splits-off`, which
proves `grp.products.complete-holomorph-internal-direct-product`. -/
theorem aCompleteNormalSubgroupSplitsOff (h : IsComplete G) :
    -- the copy of `G` and its centraliser are normal, and `Hol(G)` is their internal direct product
    (base G).Normal ∧ (C).Normal ∧
    (base G : Set (HolomorphGroup G)) * (C : Set (HolomorphGroup G)) = Set.univ ∧ base G ⊓ C = ⊥ ∧
    (∃ μ : base G × C ≃* HolomorphGroup G,
      ∀ m c, μ (m, c) = (m : HolomorphGroup G) * (c : HolomorphGroup G)) ∧
    -- each factor is isomorphic to `G`
    Nonempty (base G ≃* G) ∧ Nonempty (C ≃* G) ∧ Nonempty (HolomorphGroup G ≃* G × G) ∧
    -- in `Sym(G)` the factors are the left and the right translations
    (base G).map Θ = HolLeftTranslations G ∧ (C).map Θ = HolRightTranslations G := by
  have hM := transfer (baseIso G) h
  obtain ⟨nC, full, meet⟩ := complete_normal_splits (base G) hM
  have comp : (base G).IsComplement' C :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 meet) full
  let μ : base G × C ≃* HolomorphGroup G :=
    holCompleteNormalSubgroupDirectFactor (base G) hM.centre hM.inner
  -- `C ≅ Hol(G) / Ĝ ≅ Aut(G) = Inn(G) ≅ G`
  let c : C ≃* G :=
    (comp.symm.QuotientMulEquiv.symm.trans (quotientIso G)).trans (innerIso h).symm
  refine ⟨base_normal G, nC, full, meet, ⟨μ, fun _ _ => rfl⟩, ⟨(baseIso G).symm⟩, ⟨c⟩,
    ⟨μ.symm.trans ((baseIso G).symm.prodCongr c)⟩, ?_, ?_⟩
  · rw [base, ← MonoidHom.range_comp]
    refine congrArg MonoidHom.range (MonoidHom.ext fun g => Equiv.ext fun x => rfl)
  · rw [centralizer_base, Subgroup.map_comap_eq]
    exact inf_eq_right.2 (determinedByImageOfIdentity G).right_le_holomorph

end Arche.Lessons.GroupProofs.ProductsSemidirect2.CompleteSplitsOff
