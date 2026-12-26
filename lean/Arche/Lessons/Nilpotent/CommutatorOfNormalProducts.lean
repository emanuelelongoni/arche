import Arche.Lessons.Nilpotent.CommutatorSubgroupBasics
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Commutators of normal subgroups and of their products: the two proofs. The commutator of
elements is `rcomm a b = a⁻¹ b⁻¹ a b`, the conjugate is `cj a g = g⁻¹ a g`. -/

namespace Arche.Lessons.Nilpotent.CommutatorOfNormalProducts

open Subgroup CommutatorSubgroupBasics
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Part 1, by conjugating the generators and reading each generator in `H` and in `K`. -/
theorem part_one (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal) :
    ⁅H, K⁆.Normal ∧ ⁅H, K⁆ ≤ H ⊓ K := by
  have conj {A : Subgroup G} (hA : A.Normal) {a : G} (ha : a ∈ A) (g : G) : cj a g ∈ A := by
    simpa [cj] using hA.conj_mem a ha g⁻¹
  constructor
  · have fixed : ∀ g ∈ (⊤ : Subgroup G), cjSub ⁅H, K⁆ g = ⁅H, K⁆ :=
      cjSub_eq_of_le fun g _ => cjSub_commutator_le fun h hh k hk => by
        rw [cj_comm]
        exact comm_mem (conj hH hh g) (conj hK hk g)
    exact normalizer_eq_top_iff.mp
      (eq_top_iff.mpr fun g hg => cjSub_eq_iff_mem_normalizer.mp (fixed g hg))
  · refine commutator_le_iff.mpr fun h hh k hk => mem_inf.mpr ⟨?_, ?_⟩
    · have : rcomm h k = h⁻¹ * cj h k := by simp [rcomm, cj, mul_assoc]
      exact this ▸ mul_mem (inv_mem hh) (conj hH hh k)
    · have : rcomm h k = cj k⁻¹ h * k := by simp [rcomm, cj]
      exact this ▸ mul_mem (conj hK (inv_mem hk) h) hk

/-- The two inclusions of Proof A. They use only that `J = HK` is a subgroup and that `K`
normalises `[H, L]`. -/
theorem expand (H K L J : Subgroup G) (hJ : (J : Set G) = H * K)
    (norm : ∀ k ∈ K, cjSub ⁅H, L⁆ k = ⁅H, L⁆) : ⁅J, L⁆ = ⁅H, L⁆ ⊔ ⁅K, L⁆ := by
  apply le_antisymm
  · refine commutator_le_iff.mpr fun x hx l hl => ?_
    obtain ⟨h, hh, k, hk, rfl⟩ : x ∈ (H : Set G) * K := hJ ▸ hx
    change rcomm (h * k) l ∈ _
    rw [comm_mul_left]
    exact mul_mem (mem_sup_left (cjSub_le_iff.mp (norm k hk).le _ (comm_mem hh hl)))
      (mem_sup_right (comm_mem hk hl))
  · have hHJ : H ≤ J := fun h hh => by
      rw [← SetLike.mem_coe, hJ]; exact ⟨h, hh, 1, one_mem K, mul_one h⟩
    have hKJ : K ≤ J := fun k hk => by
      rw [← SetLike.mem_coe, hJ]; exact ⟨1, one_mem H, k, hk, one_mul k⟩
    exact sup_le (mono hHJ le_rfl) (mono hKJ le_rfl)

/-- The remark after the theorem: if `HK` is a subgroup `J` and `K` normalises `[H, L]`, then
`[J, L]` is the set product `[H, L] [K, L]`; no normality is assumed. -/
theorem without_normality (H K L J : Subgroup G) (hJ : (J : Set G) = H * K)
    (norm : ∀ k ∈ K, cjSub ⁅H, L⁆ k = ⁅H, L⁆) :
    ((⁅J, L⁆ : Subgroup G) : Set G) = ((⁅H, L⁆ : Subgroup G) : Set G) * ((⁅K, L⁆ : Subgroup G) : Set G) := by
  rw [expand H K L J hJ norm]
  apply coe_mul_of_right_le_normalizer_left
  have hK : K ≤ normalizer ((⁅H, L⁆ : Subgroup G) : Set G) :=
    fun k hk => cjSub_eq_iff_mem_normalizer.mp (norm k hk)
  have hL : L ≤ normalizer ((⁅H, L⁆ : Subgroup G) : Set G) :=
    fun l hl => cjSub_eq_iff_mem_normalizer.mp (right_normalises H L l hl)
  refine commutator_le_iff.mpr fun k hk l hl => ?_
  exact mul_mem (mul_mem (mul_mem (inv_mem (hK hk)) (inv_mem (hL hl))) (hK hk)) (hL hl)

/-- grp.nilpotent.commutator-of-normal-products.proof-expand-the-commutator.
Both parts of the theorem, and the remark that follows it. The subgroup `HK` is `H ⊔ K`, whose
elements are the products `h k`. -/
theorem expandTheCommutator {G : Type*} [Group G] :
    (∀ H K L : Subgroup G, H.Normal → K.Normal → L.Normal →
      (⁅H, K⁆.Normal ∧ ⁅H, K⁆ ≤ H ⊓ K) ∧
      ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ∧
      ((⁅H ⊔ K, L⁆ : Subgroup G) : Set G) = ((⁅H, L⁆ : Subgroup G) : Set G) * ((⁅K, L⁆ : Subgroup G) : Set G) ∧
      ⁅H ⊔ K, L⁆.Normal) ∧
    (∀ H K L J : Subgroup G, (J : Set G) = (H : Set G) * (K : Set G) →
      (∀ k ∈ K, cjSub ⁅H, L⁆ k = ⁅H, L⁆) →
      ((⁅J, L⁆ : Subgroup G) : Set G) = ((⁅H, L⁆ : Subgroup G) : Set G) * ((⁅K, L⁆ : Subgroup G) : Set G)) := by
  refine ⟨fun H K L hH hK hL => ?_, without_normality⟩
  have hHL := (part_one H L hH hL).1
  have hKL := (part_one K L hK hL).1
  have hJ : ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := mul_normal H K
  have eq := expand H K L (H ⊔ K) hJ fun k _ =>
    cjSub_eq_iff_mem_normalizer.mpr (normalizer_eq_top_iff.mpr hHL ▸ mem_top k)
  refine ⟨part_one H K hH hK, hJ, ?_, ?_⟩
  · rw [eq]; exact mul_normal _ _
  · rw [eq]; exact sup_normal _ _

/-- grp.nilpotent.commutator-of-normal-products.proof-centralise-in-the-quotient.
Part 2 of the theorem, through the centraliser of the image of `L` in `G / [H, L] [K, L]`. -/
theorem centraliseInTheQuotient {G : Type*} [Group G] (H K L : Subgroup G)
    (hH : H.Normal) (hK : K.Normal) (hL : L.Normal) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ∧
    ((⁅H ⊔ K, L⁆ : Subgroup G) : Set G) = ((⁅H, L⁆ : Subgroup G) : Set G) * ((⁅K, L⁆ : Subgroup G) : Set G) := by
  refine ⟨mul_normal H K, ?_⟩
  have hHL := (part_one H L hH hL).1
  have hKL := (part_one K L hK hL).1
  let M : Subgroup G := ⁅H, L⁆ ⊔ ⁅K, L⁆
  have hM : M.Normal := sup_normal _ _
  have ge : M ≤ ⁅H ⊔ K, L⁆ := sup_le (mono le_sup_left le_rfl) (mono le_sup_right le_rfl)
  let q := QuotientGroup.mk' M
  have toCent {A : Subgroup G} (hA : ⁅A, L⁆ ≤ M) :
      A.map q ≤ centralizer (L.map q : Set (G ⧸ M)) := fun x hx =>
    mem_centralizer_iff.mpr fun y hy => ((le_normal_iff A L M).mp hA x hx y hy).symm.eq
  have both : (H ⊔ K).map q ≤ centralizer (L.map q : Set (G ⧸ M)) := by
    rw [Subgroup.map_sup]
    exact sup_le (toCent le_sup_left) (toCent le_sup_right)
  have le : ⁅H ⊔ K, L⁆ ≤ M := (le_normal_iff (H ⊔ K) L M).mpr fun x hx y hy =>
    (mem_centralizer_iff.mp (both hx) y hy).symm
  rw [le_antisymm le ge]
  exact mul_normal _ _

end Arche.Lessons.Nilpotent.CommutatorOfNormalProducts
