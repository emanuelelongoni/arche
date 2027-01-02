import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic

/-!
# Classes of groups closed under isomorphism, quotients and extensions

If `H` and the normal subgroup `N` of `G` lie in such a class, so does `HN`: once by the second
isomorphism theorem, once by the semidirect product `N ⋊ H`.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.ClosedClasses

open Subgroup
open scoped Pointwise

universe u

/-- The claim, for a class `X` of groups (a property of groups in a universe): if `X` is closed under
isomorphism, quotients and extensions, and `H` and the normal subgroup `N` of `G` are in `X`, then the
set `HN` is a subgroup and is in `X`. -/
def ProductInClosedClass (X : ∀ (A : Type u) [Group A], Prop) : Prop :=
  (∀ (A B : Type u) [Group A] [Group B], X A → Nonempty (B ≃* A) → X B) →
  (∀ (A : Type u) [Group A] (K : Subgroup A) [K.Normal], X A → X (A ⧸ K)) →
  (∀ (A : Type u) [Group A] (K : Subgroup A) [K.Normal], X K → X (A ⧸ K) → X A) →
  ∀ (G : Type u) [Group G] (H N : Subgroup G) [N.Normal], X H → X N →
    ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (N : Set G) ∧ X P

/-- `grp.homs.extension-closed-class.proof-second-isomorphism`: `N` is normal in `HN` and `HN/N` is
isomorphic to `H/(H ∩ N)`, a quotient of `H`. -/
theorem product_by_second_isomorphism (X : ∀ (A : Type u) [Group A], Prop) :
    ProductInClosedClass X := by
  intro iso quo ext G _ H N _ hH hN
  refine ⟨H ⊔ N, mul_normal H N, ?_⟩
  have h1 : X (H ⧸ N.subgroupOf H) := quo H (N.subgroupOf H) hH
  have h2 : X (↥(H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)) :=
    iso _ _ h1 ⟨(QuotientGroup.quotientInfEquivProdNormalQuotient H N).symm⟩
  have h3 : X (N.subgroupOf (H ⊔ N)) := iso _ _ hN ⟨subgroupOfEquivOfLe le_sup_right⟩
  exact ext _ (N.subgroupOf (H ⊔ N)) h3 h2

/-- `grp.homs.extension-closed-class.proof-quotient-of-semidirect-product`: `N ⋊ H` is an extension of
a copy of `N` by `H`, hence in the class, and `(n, h) ↦ nh` maps it onto `NH = HN`. -/
theorem product_by_semidirect_product (X : ∀ (A : Type u) [Group A], Prop) :
    ProductInClosedClass X := by
  intro iso quo ext G _ H N _ hH hN
  -- `H` acts on `N` by conjugation
  let act : H →* MulAut N := MulAut.conjNormal.comp H.subtype
  have act_apply (h : H) (n : N) : ((act h n : N) : G) = h * n * (h : G)⁻¹ := by
    simp [act, MulAut.conjNormal_apply]
  -- the projection onto `H`, its kernel and its quotient
  let π : N ⋊[act] H →* H := SemidirectProduct.rightHom
  have hπ : Function.Surjective π := SemidirectProduct.rightHom_surjective
  let j : N →* N ⋊[act] H := SemidirectProduct.inl
  have hj : j.range = π.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have hker : X π.ker := by
    refine iso _ _ hN ⟨((MonoidHom.ofInjective (f := j) SemidirectProduct.inl_injective).trans
      (MulEquiv.subgroupCongr hj)).symm⟩
  have hP : X (N ⋊[act] H) :=
    ext _ π.ker hker (iso _ _ hH ⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩)
  -- the map `(n, h) ↦ nh`
  let μ : N ⋊[act] H →* G := MonoidHom.mk' (fun p => (p.left : G) * (p.right : G)) (by
    intro p q
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
      Subgroup.coe_mul, act_apply]
    group)
  refine ⟨μ.range, ?_, ?_⟩
  · have hNH : (μ.range : Set G) = (N : Set G) * (H : Set G) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact Set.mul_mem_mul p.left.2 p.right.2
      · rintro ⟨n, hn, h, hh, rfl⟩
        exact ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, rfl⟩
    rw [hNH, ← normal_mul, ← mul_normal, sup_comm]
  · exact iso _ _ (quo _ μ.ker hP) ⟨(QuotientGroup.quotientKerEquivRange μ).symm⟩

end Arche.Lessons.GroupProofs.Homomorphisms.ClosedClasses
