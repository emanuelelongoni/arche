import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pointwise.Set.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.CommutingSubgroups

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The product set of two subgroups that commute elementwise, as a subgroup. -/
def productSubgroup (H K : Subgroup G) (comm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) : Subgroup G where
  carrier := (H : Set G) * (K : Set G)
  one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
  mul_mem' := by
    rintro _ _ ⟨h, hh, k, hk, rfl⟩ ⟨h', hh', k', hk', rfl⟩
    refine ⟨h * h', H.mul_mem hh hh', k * k', K.mul_mem hk hk', ?_⟩
    calc h * h' * (k * k') = h * (h' * k) * k' := by simp only [mul_assoc]
      _ = h * (k * h') * k' := by rw [comm h' hh' k hk]
      _ = h * k * (h' * k') := by simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    refine ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
    calc h⁻¹ * k⁻¹ = k⁻¹ * h⁻¹ := comm _ (H.inv_mem hh) _ (K.inv_mem hk)
      _ = (h * k)⁻¹ := (mul_inv_rev h k).symm

/-- `grp.products.commuting-subgroups-product.proof-check-closure`: if `H` and `K` commute
elementwise, the set `HK` is a subgroup and equals the join of `H` and `K`; if they also generate
`G`, then `G = HK`. -/
theorem commuting_subgroups_product (H K : Subgroup G)
    (comm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) :
    (∃ P : Subgroup G, (P : Set G) = (H : Set G) * (K : Set G) ∧
      P = Subgroup.closure ((H : Set G) ∪ (K : Set G))) ∧
    (Subgroup.closure ((H : Set G) ∪ (K : Set G)) = ⊤ →
      (H : Set G) * (K : Set G) = Set.univ) := by
  have join : productSubgroup H K comm = Subgroup.closure ((H : Set G) ∪ (K : Set G)) := by
    apply le_antisymm
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl hh))
        (Subgroup.subset_closure (Or.inr hk))
    · rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · exact ⟨x, hx, 1, K.one_mem, mul_one x⟩
      · exact ⟨1, H.one_mem, x, hx, one_mul x⟩
  refine ⟨⟨productSubgroup H K comm, rfl, join⟩, fun generate => ?_⟩
  exact congrArg (fun P : Subgroup G => (P : Set G)) (join.trans generate)

end Arche.Lessons.GroupProofs.ProductsDirect2.CommutingSubgroups
