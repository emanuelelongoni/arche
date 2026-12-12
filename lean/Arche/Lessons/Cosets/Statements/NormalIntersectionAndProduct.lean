import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalIntersectionAndProduct

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

variable {ι : Type*}

def familySetProduct (H : ι → Subgroup G) : List ι → Set G
  | [] => 1
  | i :: l => (H i : Set G) * familySetProduct H l

private theorem familyProductOne (H : ι → Subgroup G) (l : List ι) :
    (1 : G) ∈ familySetProduct H l := by
  induction l with
  | nil => simp [familySetProduct]
  | cons i l ih =>
    exact Set.mem_mul.mpr ⟨1, (H i).one_mem, 1, ih, mul_one _⟩

private theorem familyProductContains (H : ι → Subgroup G) (l : List ι)
    {i : ι} (hi : i ∈ l) : (H i : Set G) ⊆ familySetProduct H l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    intro x hx
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Set.mem_mul.mpr ⟨x, hx, 1, familyProductOne H l, mul_one _⟩
    · exact Set.mem_mul.mpr ⟨1, (H j).one_mem, x, ih hi hx, one_mul _⟩

private theorem familyProductInside (H : ι → Subgroup G) (l : List ι) (X : Subgroup G)
    (bounds : ∀ i ∈ l, H i ≤ X) : familySetProduct H l ⊆ X := by
  induction l with
  | nil => simp [familySetProduct]
  | cons i l ih =>
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
    exact X.mul_mem (bounds i (List.mem_cons_self) ha)
      ((ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))) hb)

private theorem familyProductByAdjacentSwaps (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i)
    {l m : List ι} (p : l.Perm m) : familySetProduct H l = familySetProduct H m := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [familySetProduct, ih]
  | swap i j l =>
    simp only [familySetProduct, ← mul_assoc, swap j i]
  | trans p q hp hq => exact hp.trans hq

private theorem familyProductOfSublist (H : ι → Subgroup G) {l m : List ι}
    (h : l.Sublist m) : familySetProduct H l ⊆ familySetProduct H m := by
  induction h with
  | slnil => exact Set.Subset.rfl
  | cons i h ih =>
    intro x hx
    exact Set.mem_mul.mpr ⟨1, (H i).one_mem, x, ih hx, one_mul _⟩
  | cons_cons i h ih =>
    exact Set.mul_subset_mul (Set.Subset.rfl) ih

private theorem familyProductBySupport (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i)
    {l m : List ι} (hl : l.Nodup) (hm : m.Nodup) (sub : ∀ i ∈ l, i ∈ m) :
    familySetProduct H l ⊆ familySetProduct H m := by
  classical
  let k := m.filter (fun i => decide (i ∈ l))
  have p : l.Perm k := (List.perm_ext_iff_of_nodup hl (hm.filter _)).mpr (by
    intro i
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨sub i h, h⟩, fun h => h.2⟩)
  rw [familyProductByAdjacentSwaps H swap p]
  exact familyProductOfSublist H (List.filter_sublist ..)

def distinctFamilyProducts (H : ι → Subgroup G) : Set G :=
  {x | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧ x ∈ familySetProduct H l}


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
