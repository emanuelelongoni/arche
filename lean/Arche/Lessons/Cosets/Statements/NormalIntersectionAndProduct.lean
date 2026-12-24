import Mathlib
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.Statements.NormalIntersectionAndProduct

open Arche.Lessons.Cosets.SubgroupProducts (familySetProduct familyProductOne familyProductContains familyProductInside familyProductByAdjacentSwaps familyProductOfSublist familyProductBySupport distinctFamilyProducts)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

variable {ι : Type*}

private theorem normalJoin {ι : Type*} (H : ι → Subgroup G) (normals : ∀ i, (H i).Normal) :
    (⨆ i, H i).Normal := by
  rw [normal_iff_map_conj_eq]
  intro g
  rw [Subgroup.map_iSup]
  congr 1
  funext i
  exact normal_iff_map_conj_eq.mp (normals i) g

private theorem finiteFamilyJoin (H : ι → Subgroup G) (normals : ∀ i, (H i).Normal)
    (l : List ι) : (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = familySetProduct H l := by
  induction l with
  | nil =>
    have eq : (⨆ i : {i // i ∈ ([] : List ι)}, H i.val) = ⊥ := by simp
    rw [eq]
    rfl
  | cons i l ih =>
    let J := ⨆ j : {j // j ∈ l}, H j.val
    let : J.Normal := normalJoin _ (fun j => normals j.val)
    have eq : (⨆ j : {j // j ∈ i :: l}, H j.val) = H i ⊔ J := by
      apply le_antisymm
      · apply iSup_le
        rintro ⟨j, hj⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_sup_left
        · exact (le_iSup (fun k : {k // k ∈ l} => H k.val) ⟨j, hj⟩).trans le_sup_right
      · apply sup_le
        · exact le_iSup (fun k : {k // k ∈ i :: l} => H k.val) ⟨i, List.mem_cons_self⟩
        · apply iSup_le
          intro j
          exact le_iSup (fun k : {k // k ∈ i :: l} => H k.val) ⟨j, List.mem_cons_of_mem _ j.property⟩
    rw [eq, mul_normal, familySetProduct, ← ih]

private theorem familyJoinByDirectedUnion [Nonempty ι] (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) :
    (↑(⨆ i, H i) : Set G) = distinctFamilyProducts H := by
  classical
  have swap (i j : ι) : (H i : Set G) * H j = (H j : Set G) * H i := by
    let := normals j
    exact set_mul_normal_comm _ _
  obtain ⟨i⟩ := ‹Nonempty ι›
  have one : (1 : G) ∈ distinctFamilyProducts H :=
    ⟨[i], by simp, by simp, familyProductOne H [i]⟩
  have step (x y : G) (hx : x ∈ distinctFamilyProducts H) (hy : y ∈ distinctFamilyProducts H) :
      x * y⁻¹ ∈ distinctFamilyProducts H := by
    obtain ⟨l, hl, hln, hx⟩ := hx
    obtain ⟨m, _, hmn, hy⟩ := hy
    let u := (l ++ m).dedup
    have nd : u.Nodup := List.nodup_dedup _
    have lu : ∀ j ∈ l, j ∈ u := fun j hj => List.mem_dedup.mpr (List.mem_append_left _ hj)
    have mu : ∀ j ∈ m, j ∈ u := fun j hj => List.mem_dedup.mpr (List.mem_append_right _ hj)
    have nonempty : u ≠ [] := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil l hl
      exact List.ne_nil_of_mem (lu z hz)
    have xu := familyProductBySupport H swap hln nd lu hx
    have yu := familyProductBySupport H swap hmn nd mu hy
    rw [← finiteFamilyJoin H normals u] at xu yu
    refine ⟨u, nonempty, nd, ?_⟩
    rw [← finiteFamilyJoin H normals u]
    exact Subgroup.mul_mem _ xu (Subgroup.inv_mem _ yu)
  let X := Subgroup.ofDiv (distinctFamilyProducts H) ⟨1, one⟩ (fun x hx y hy => step x y hx hy)
  change (↑(⨆ i, H i) : Set G) = (X : Set G)
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro j x hx
    exact ⟨[j], by simp, by simp, familyProductContains H [j] (by simp) hx⟩
  · rintro x ⟨l, _, _, hx⟩
    exact familyProductInside H l _ (fun j _ => le_iSup H j) hx

/-- Source: grp.cosets.normal-intersection-and-product. -/
theorem normalIntersectionAndProduct {ι : Type*} :
    (∀ H : ι → Subgroup G, (∀ i, (H i).Normal) → (⨅ i, H i).Normal) ∧
    (∀ (N M : Subgroup G) [N.Normal] [M.Normal],
      (N : Set G) * (M : Set G) = (M : Set G) * (N : Set G) ∧
      (↑(N ⊔ M) : Set G) = (N : Set G) * (M : Set G) ∧ (N ⊔ M).Normal) ∧
    (∀ (H : ι → Subgroup G), (∀ i, (H i).Normal) →
      (∀ i j, (H i : Set G) * (H j : Set G) = (H j : Set G) * (H i : Set G)) ∧
      (∀ [Nonempty ι], (↑(⨆ i, H i) : Set G) =
        {x | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧ x ∈ familySetProduct H l}) ∧
      (⨆ i, H i).Normal ∧
      (∀ l : List ι, (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = familySetProduct H l)) ∧
    (∀ S : Set (Subgroup G), (∀ N ∈ S, N.Normal) →
      (sInf S).Normal ∧ IsGLB S (sInf S) ∧ (sSup S).Normal ∧ IsLUB S (sSup S)) ∧
    sInf (∅ : Set (Subgroup G)) = ⊤ ∧ sSup (∅ : Set (Subgroup G)) = ⊥ := by
  refine ⟨fun _ h => normal_iInf_normal h,
    fun N M _ _ => ⟨set_mul_normal_comm _ _, mul_normal N M, inferInstance⟩,
    ?_, ?_, sInf_empty, sSup_empty⟩
  · intro H h
    refine ⟨fun i j => ?_, fun [Nonempty ι] => familyJoinByDirectedUnion H h, normalJoin H h,
      finiteFamilyJoin H h⟩
    let := h j
    exact set_mul_normal_comm _ _
  · intro S h
    refine ⟨?_, isGLB_sInf _, ?_, isLUB_sSup _⟩
    · rw [sInf_eq_iInf']
      exact normal_iInf_normal (fun i => h i i.property)
    · rw [sSup_eq_iSup']
      exact normalJoin _ (fun i => h i i.property)

end Arche.Lessons.Cosets.Statements.NormalIntersectionAndProduct
