import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Complement
import Mathlib.Data.ZMod.QuotientGroup

set_option autoImplicit false

/-! Every extension with a free quotient splits: lift a basis. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.FreeQuotient

variable {X N G F H : Type*} [Group N] [Group G] [Group F] [Group H]

theorem lift_basis (b : FreeGroupBasis X F) (g : X → G) (x : X) : b.lift g (b x) = g x := by
  rw [b.lift_apply_apply, b.repr_apply_coe, FreeGroup.lift_apply_of]

/-- The homomorphism that sends each basis element to the chosen lift is a section, because
`π ∘ s` and the identity agree on the basis. -/
def liftBasis (S : GroupExtension N G F) (b : FreeGroupBasis X F) (g : X → G)
    (hg : ∀ x, S.rightHom (g x) = b x) : S.Splitting where
  __ := b.lift g
  rightInverse_rightHom := by
    have h : S.rightHom.comp (b.lift g) = MonoidHom.id F := by
      apply b.ext_hom
      intro x
      change S.rightHom (b.lift g (b x)) = b x
      rw [lift_basis, hg]
    exact fun y => DFunLike.congr_fun h y

theorem liftBasis_apply (S : GroupExtension N G F) (b : FreeGroupBasis X F) (g : X → G)
    (hg : ∀ x, S.rightHom (g x) = b x) (x : X) : liftBasis S b g hg (b x) = g x :=
  lift_basis b g x

theorem splitting_ext (S : GroupExtension N G F) (b : FreeGroupBasis X F) (s s' : S.Splitting)
    (h : ∀ x, s (b x) = s' (b x)) : s = s' := by
  have := b.ext_hom (s : F →* G) (s' : F →* G) h
  exact DFunLike.coe_injective (congrArg (fun f : F →* G => (f : F → G)) this)

/-- An infinite cyclic group is free on any generator. -/
theorem basis_of_infinite_cyclic [Infinite F] (t : F) (ht : ∀ q, q ∈ Subgroup.zpowers t) :
    ∃ b : FreeGroupBasis Unit F, b () = t := by
  have inj : Function.Injective (zpowersHom F t) := by
    have : ¬ IsOfFinOrder t := by
      intro h
      have : (Set.univ : Set F).Finite :=
        have : Finite (Subgroup.zpowers t) := finite_zpowers.2 h
        (Set.toFinite (Subgroup.zpowers t : Set F)).subset fun q _ => ht q
      exact Set.infinite_univ this
    exact fun a b h => injective_zpow_iff_not_isOfFinOrder.2 this h
  let e : Multiplicative ℤ ≃* F := MulEquiv.ofBijective (zpowersHom F t) ⟨inj, fun q => by
    obtain ⟨k, hk⟩ := ht q
    exact ⟨Multiplicative.ofAdd k, hk⟩⟩
  refine ⟨(FreeGroupBasis.ofFreeGroup Unit).map (FreeGroup.mulEquivIntOfUnique.trans e), ?_⟩
  rw [FreeGroupBasis.map_apply, FreeGroupBasis.ofFreeGroup_apply, MulEquiv.trans_apply]
  have : FreeGroup.mulEquivIntOfUnique (FreeGroup.of ()) = Multiplicative.ofAdd (1 : ℤ) := by
    change Multiplicative.ofAdd (FreeGroup.equivIntOfUnique (FreeGroup.of ())) = _
    simp [FreeGroup.equivIntOfUnique]
  rw [this]
  exact zpow_one t

/-- The extension of a normal subgroup by the quotient. -/
def quotientExtension (M : Subgroup H) [M.Normal] : GroupExtension M H (H ⧸ M) where
  inl := M.subtype
  rightHom := QuotientGroup.mk' M
  inl_injective := M.subtype_injective
  range_inl_eq_ker_rightHom := by rw [M.range_subtype, QuotientGroup.ker_mk']
  rightHom_surjective := QuotientGroup.mk'_surjective M

theorem complement_of_generator (M : Subgroup H) [M.Normal] [Infinite (H ⧸ M)] (c : H)
    (hc : ∀ q : H ⧸ M, q ∈ Subgroup.zpowers (c : H ⧸ M)) :
    M.IsComplement' (Subgroup.zpowers c) := by
  obtain ⟨b, hb⟩ := basis_of_infinite_cyclic (c : H ⧸ M) hc
  let s := liftBasis (quotientExtension M) b (fun _ => c) (fun _ => hb.symm)
  have hs : s (c : H ⧸ M) = c := by rw [← hb]; exact liftBasis_apply _ b _ _ ()
  have pow (k : ℤ) : s ((c ^ k : H) : H ⧸ M) = c ^ k := by
    rw [QuotientGroup.mk_zpow, map_zpow, hs]
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    rintro _ hx ⟨k, rfl⟩
    have h := pow k
    rw [(QuotientGroup.eq_one_iff _).2 hx, map_one] at h
    exact h.symm
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨k, hk⟩ := hc (g : H ⧸ M)
    refine ⟨g * (c ^ k)⁻¹, ?_, c ^ k, ⟨k, rfl⟩, inv_mul_cancel_right _ _⟩
    apply (QuotientGroup.eq_one_iff _).1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow]
    exact mul_inv_eq_one.2 hk.symm

/-- grp.extensions.free-quotient-splits.proof-lift-a-basis. The quotient `F` is free with basis `b`
indexed by `X`. A `Splitting` is a homomorphic section. The last clause is the case of an infinite
cyclic quotient `H / M`. -/
theorem free_quotient_splits (S : GroupExtension N G F) (b : FreeGroupBasis X F)
    (M : Subgroup H) [M.Normal] :
    (∀ g : X → G, (∀ x, S.rightHom (g x) = b x) →
      ∃! s : S.Splitting, ∀ x, s (b x) = g x) ∧
    (∀ s : S.Splitting, ∃ (g : X → G) (hg : ∀ x, S.rightHom (g x) = b x),
      s = liftBasis S b g hg) ∧
    Nonempty S.Splitting ∧
    (∃ φ : F →* MulAut N, Nonempty ((SemidirectProduct.toGroupExtension φ).Equiv S) ∧
      Nonempty (G ≃* N ⋊[φ] F)) ∧
    (Infinite (H ⧸ M) → ∀ c : H, (∀ q : H ⧸ M, q ∈ Subgroup.zpowers (c : H ⧸ M)) →
      M.IsComplement' (Subgroup.zpowers c)) := by
  have split : Nonempty S.Splitting := by
    choose g hg using fun x => S.rightHom_surjective (b x)
    exact ⟨liftBasis S b g hg⟩
  refine ⟨fun g hg => ⟨liftBasis S b g hg, liftBasis_apply S b g hg, fun s hs => ?_⟩,
    fun s => ⟨fun x => s (b x), fun x => s.rightHom_splitting _, ?_⟩, split, ?_,
    fun _ c hc => complement_of_generator M c hc⟩
  · exact splitting_ext S b _ _ fun x => (hs x).trans (liftBasis_apply S b g hg x).symm
  · exact splitting_ext S b _ _ fun x =>
      (liftBasis_apply S b (fun x => s (b x)) (fun x => s.rightHom_splitting _) x).symm
  · obtain ⟨s⟩ := split
    exact ⟨s.conjAct, ⟨s.semidirectProductToGroupExtensionEquiv⟩,
      ⟨s.semidirectProductMulEquiv.symm⟩⟩

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.FreeQuotient
