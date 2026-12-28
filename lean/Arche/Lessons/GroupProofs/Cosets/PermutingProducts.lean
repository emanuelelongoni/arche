import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-!
# Products of permuting subgroups

Certificates for three proofs of the cosets cluster in which a product of two subgroups is recognised
as a subgroup: a maximal subgroup that permutes with its conjugates is normal, the modular identity
for permuting subgroups, and the product of a subgroup with one that normalises it.

The conjugate `g H g⁻¹` is written `MulAut.conj g • H`; the coset `gH` is `g • (H : Set G)` and the
coset `Hg` is `MulOpposite.op g • (H : Set G)`.
-/

namespace Arche.Lessons.GroupProofs.Cosets.PermutingProducts

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem conj_mem_smul (H : Subgroup G) {x : G} (hx : x ∈ H) (g : G) :
    g * x * g⁻¹ ∈ MulAut.conj g • H :=
  (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx, rfl⟩

/-- The cited theorem on products of subgroups: if `HK = KH`, the product set is the join. -/
theorem coe_sup_of_permute (H K : Subgroup G) (h : (H : Set G) * K = (K : Set G) * H) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K := by
  let P : Subgroup G :=
    { carrier := (H : Set G) * K
      one_mem' := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        intro a b ha hb
        have e : ((H : Set G) * K) * ((H : Set G) * K) = (H : Set G) * K := by
          calc ((H : Set G) * K) * ((H : Set G) * K)
              = (H : Set G) * ((K : Set G) * H) * K := by simp only [mul_assoc]
            _ = ((H : Set G) * H) * ((K : Set G) * K) := by rw [← h]; simp only [mul_assoc]
            _ = (H : Set G) * K := by rw [coe_mul_coe, coe_mul_coe]
        exact e ▸ Set.mul_mem_mul ha hb
      inv_mem' := by
        intro a ha
        have e : ((H : Set G) * K)⁻¹ = (H : Set G) * K := by
          rw [mul_inv_rev, inv_coe_set, inv_coe_set, h]
        rw [← e]
        exact Set.inv_mem_inv.mpr ha }
  have le : H ⊔ K ≤ P := sup_le
    (fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one x⟩)
    (fun x hx => Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul x⟩)
  apply Set.Subset.antisymm le
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem_sup hx hy

/-- The remark on the second case: no proper subgroup `H` has `G = H · gHg⁻¹`. -/
theorem product_with_conjugate_ne_univ (H : Subgroup G) (proper : H ≠ ⊤) (g : G) :
    (H : Set G) * ((MulAut.conj g • H : Subgroup G) : Set G) ≠ Set.univ := by
  intro full
  obtain ⟨H', hH'⟩ : ∃ H' : Subgroup G, H' = MulAut.conj g • H := ⟨_, rfl⟩
  rw [← hH'] at full
  -- inverting, also `H' H = G`, so `g = x m` with `x ∈ H'` and `m ∈ H`
  have full' : (H' : Set G) * (H : Set G) = Set.univ := by
    have := congrArg (·⁻¹) full
    simpa only [mul_inv_rev, inv_coe_set, Set.inv_univ] using this
  have hg : g ∈ (H' : Set G) * (H : Set G) := by rw [full']; exact Set.mem_univ g
  obtain ⟨x, hx, m, hm, e⟩ := Set.mem_mul.mp hg
  -- `H' = x (m H m⁻¹) x⁻¹ = x H x⁻¹`
  have h1 : H' = MulAut.conj x • H := by
    rw [hH', ← e, map_mul, mul_smul, conj_smul_eq_self_of_mem hm]
  -- conjugating by `x⁻¹`, which lies in `H'`, gives `H' = H`
  have h2 : H' = H := by
    have h3 : MulAut.conj x⁻¹ • H' = H := by
      rw [h1, map_inv, inv_smul_smul]
    rwa [conj_smul_eq_self_of_mem (H'.inv_mem hx)] at h3
  rw [h2, coe_mul_coe] at full
  exact proper (SetLike.coe_injective full)

/-- `grp.cosets.maximal-permutable-normal.proof-product-with-a-conjugate`.
`M · gMg⁻¹` is a subgroup containing `M`, so it is `M` or `G`. It is not `G`, by writing `g` as a
product; so `gMg⁻¹ ⊆ M`, for every `g`. The second part is the case of a permutable subgroup. -/
theorem maximal_permuting_normal (M : Subgroup G) (proper : M ≠ ⊤)
    (maximal : ∀ K : Subgroup G, M ≤ K → K = M ∨ K = ⊤) :
    ((∀ g : G, (M : Set G) * ((MulAut.conj g • M : Subgroup G) : Set G) =
        ((MulAut.conj g • M : Subgroup G) : Set G) * M) → M.Normal) ∧
    ((∀ K : Subgroup G, (M : Set G) * K = (K : Set G) * M) → M.Normal) := by
  have main : (∀ g : G, (M : Set G) * ((MulAut.conj g • M : Subgroup G) : Set G) =
      ((MulAut.conj g • M : Subgroup G) : Set G) * M) → M.Normal := by
    intro permute
    refine ⟨fun x hx g => ?_⟩
    have product := coe_sup_of_permute M (MulAut.conj g • M) (permute g)
    rcases maximal (M ⊔ MulAut.conj g • M) le_sup_left with h | h
    · have incl : MulAut.conj g • M ≤ M := le_sup_right.trans h.le
      exact incl (conj_mem_smul M hx g)
    · rw [h, coe_top] at product
      exact absurd product.symm (product_with_conjugate_ne_univ M proper g)
  exact ⟨main, fun h => main fun g => h _⟩

/-- Dedekind's law for subgroups `H ≤ L` and `K`, both equalities, by chasing one element. -/
theorem dedekind (H K L : Subgroup G) (hHL : H ≤ L) :
    (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((H : Set G) * K) ∩ L ∧
    ((K ⊓ L : Subgroup G) : Set G) * H = ((K : Set G) * H) ∩ L := by
  constructor
  · ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨Set.mul_mem_mul hh hk.1, L.mul_mem (hHL hh) hk.2⟩
    · rintro ⟨⟨h, hh, k, hk, rfl⟩, hL⟩
      exact Set.mul_mem_mul hh ⟨hk, (L.mul_mem_cancel_left (hHL hh)).mp hL⟩
  · ext x
    constructor
    · rintro ⟨k, hk, h, hh, rfl⟩
      exact ⟨Set.mul_mem_mul hk.1 hh, L.mul_mem hk.2 (hHL hh)⟩
    · rintro ⟨⟨k, hk, h, hh, rfl⟩, hL⟩
      exact Set.mul_mem_mul ⟨hk, (L.mul_mem_cancel_right (hHL hh)).mp hL⟩ hh

/-- `grp.cosets.modular-identity-for-permuting-subgroups.proof-products-are-joins`.
Dedekind's law, used on both sides of `HK = KH`, shows that `H` and `K ∩ L` permute; then both
products are joins and the law is the identity between joins. -/
theorem modular_identity (H K L : Subgroup G) (hHL : H ≤ L)
    (permute : (H : Set G) * K = (K : Set G) * H) :
    (∃ P : Subgroup G, (P : Set G) = (H : Set G) * ((K ⊓ L : Subgroup G) : Set G)) ∧
    (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((K ⊓ L : Subgroup G) : Set G) * H ∧
    H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  obtain ⟨left, right⟩ := dedekind H K L hHL
  have big := coe_sup_of_permute H K permute
  have small : (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((K ⊓ L : Subgroup G) : Set G) * H := by
    rw [left, permute, right]
  have join := coe_sup_of_permute H (K ⊓ L) small
  refine ⟨⟨(H ⊔ K) ⊓ L, ?_⟩, small, SetLike.coe_injective ?_⟩
  · rw [coe_inf, big, left]
  · rw [join, left, coe_inf, big]

/-- `grp.cosets.normalising-product.proof-move-the-normalised-factor`.
`kHk⁻¹ = H` gives `kH = Hk`; the union over `k` gives `KH = HK`. The set `HK` contains `1`, its square
is `H(KH)K = HK`, its inverse is `KH = HK`; and conjugation by `hk` preserves `H`. -/
theorem normalising_product (H K : Subgroup G) (normalises : ∀ k ∈ K, MulAut.conj k • H = H) :
    (H : Set G) * K = (K : Set G) * H ∧
    ∃ P : Subgroup G, (P : Set G) = (H : Set G) * K ∧ H ≤ P ∧ (H.subgroupOf P).Normal := by
  have coset : ∀ k ∈ K, k • (H : Set G) = MulOpposite.op k • (H : Set G) := by
    intro k hk
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      have : k * h * k⁻¹ ∈ H := by
        rw [← normalises k hk]
        exact conj_mem_smul H hh k
      exact ⟨_, this, by simp⟩
    · rintro ⟨h, hh, rfl⟩
      rw [← normalises k hk] at hh
      obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hh
      exact ⟨y, hy, by simp⟩
  have swap : (K : Set G) * H = (H : Set G) * K := by
    rw [← smul_eq_mul (K : Set G), ← Set.iUnion_smul_set, ← Set.iUnion_op_smul_set]
    exact Set.iUnion₂_congr coset
  let P : Subgroup G :=
    { carrier := (H : Set G) * K
      one_mem' := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        intro a b ha hb
        have e : ((H : Set G) * K) * ((H : Set G) * K) = (H : Set G) * K := by
          calc ((H : Set G) * K) * ((H : Set G) * K)
              = (H : Set G) * ((K : Set G) * H) * K := by simp only [mul_assoc]
            _ = ((H : Set G) * H) * ((K : Set G) * K) := by rw [swap]; simp only [mul_assoc]
            _ = (H : Set G) * K := by rw [coe_mul_coe, coe_mul_coe]
        exact e ▸ Set.mul_mem_mul ha hb
      inv_mem' := by
        intro a ha
        have e : ((H : Set G) * K)⁻¹ = (H : Set G) * K := by
          rw [mul_inv_rev, inv_coe_set, inv_coe_set, swap]
        rw [← e]
        exact Set.inv_mem_inv.mpr ha }
  refine ⟨swap.symm, P, rfl, fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one x⟩, ?_⟩
  constructor
  rintro ⟨x, hxP⟩ hx ⟨_, h, hh, k, hk, rfl⟩
  have fixes : MulAut.conj (h * k) • H = H := by
    rw [map_mul, mul_smul, normalises k hk, conj_smul_eq_self_of_mem hh]
  change (h * k) * x * (h * k)⁻¹ ∈ H
  rw [← fixes]
  exact conj_mem_smul H hx (h * k)

end Arche.Lessons.GroupProofs.Cosets.PermutingProducts
