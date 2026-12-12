import Mathlib

namespace Arche.Lessons.Cosets.Statements.JoinOfPermutingFamily

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

variable {ι : Type*}

private theorem productIsSubgroup (H K : Subgroup G)
    (comm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ∃ X : Subgroup G, (X : Set G) = (H : Set G) * (K : Set G) := by
  have idempotent : ((H : Set G) * (K : Set G)) * ((H : Set G) * (K : Set G)) =
      (H : Set G) * (K : Set G) := calc
    _ = (H : Set G) * ((K : Set G) * (H : Set G)) * (K : Set G) := by simp [mul_assoc]
    _ = ((H : Set G) * (H : Set G)) * ((K : Set G) * (K : Set G)) := calc
      _ = (H : Set G) * ((H : Set G) * (K : Set G)) * (K : Set G) :=
        congrArg (fun T => (H : Set G) * T * (K : Set G)) comm.symm
      _ = _ := by simp only [mul_assoc]
    _ = _ := by simp
  have inverted : ((H : Set G) * (K : Set G))⁻¹ = (H : Set G) * (K : Set G) :=
    calc
      _ = (K : Set G) * (H : Set G) := by rw [mul_inv_rev]; simp
      _ = _ := comm.symm
  exact ⟨{ carrier := (H : Set G) * (K : Set G)
           one_mem' := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩
           mul_mem' := fun hx hy => idempotent ▸ Set.mul_mem_mul hx hy
           inv_mem' := fun hx => inverted ▸ Set.inv_mem_inv.mpr hx }, rfl⟩

/-- Ordered product of the subgroup carriers selected by a list of indices. -/
def familySetProduct (H : ι → Subgroup G) : List ι → Set G
  | [] => 1
  | i :: l => (H i : Set G) * familySetProduct H l

private theorem familyProductAppend (H : ι → Subgroup G) (l m : List ι) :
    familySetProduct H (l ++ m) = familySetProduct H l * familySetProduct H m := by
  induction l with
  | nil => simp [familySetProduct]
  | cons i l ih => simp only [List.cons_append, familySetProduct, ih, mul_assoc]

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

private theorem finiteFamilyJoinByBuildingPairs (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) (l : List ι) :
    (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = familySetProduct H l := by
  have build (m : List ι) : ∃ X : Subgroup G, (X : Set G) = familySetProduct H m := by
    induction m with
    | nil => exact ⟨⊥, rfl⟩
    | cons i m ih =>
      obtain ⟨X, hX⟩ := ih
      have commute : (H i : Set G) * (X : Set G) = (X : Set G) * (H i : Set G) := by
        rw [hX]
        calc
          _ = familySetProduct H (i :: m) := rfl
          _ = familySetProduct H (m ++ [i]) :=
            familyProductByAdjacentSwaps H swap (List.perm_append_singleton i m).symm
          _ = _ := by rw [familyProductAppend]; simp [familySetProduct]
      obtain ⟨Y, hY⟩ := productIsSubgroup (H i) X commute
      exact ⟨Y, by rw [hY, hX]; rfl⟩
  obtain ⟨X, hX⟩ := build l
  have e : (⨆ i : {i // i ∈ l}, H i.val) = X := by
    apply le_antisymm
    · apply iSup_le
      intro i x hx
      change x ∈ (X : Set G)
      rw [hX]
      exact familyProductContains H l i.property hx
    · intro x hx
      have mem : x ∈ familySetProduct H l := hX ▸ hx
      exact familyProductInside H l _ (fun i hi => le_iSup (fun j : {i // i ∈ l} => H j.val) ⟨i, hi⟩) mem
  rw [e, hX]

/-- Elements expressible using a nonempty list of distinct subgroup indices. -/
def distinctFamilyProducts (H : ι → Subgroup G) : Set G :=
  {x | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧ x ∈ familySetProduct H l}

private theorem familyJoinByDirectedUnion [Nonempty ι] (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) :
    (↑(⨆ i, H i) : Set G) = distinctFamilyProducts H := by
  classical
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
    rw [← finiteFamilyJoinByBuildingPairs H swap u] at xu yu
    refine ⟨u, nonempty, nd, ?_⟩
    rw [← finiteFamilyJoinByBuildingPairs H swap u]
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


/-- Source: grp.cosets.join-of-permuting-family. A nonempty finite set of indices is
presented by a nonempty list without repetitions. -/
theorem joinOfPermutingFamily [Nonempty ι] (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) :
    (∀ l m : List ι, l.Perm m → familySetProduct H l = familySetProduct H m) ∧
    (∀ l : List ι, (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = familySetProduct H l) ∧
    ((↑(⨆ i, H i) : Set G) = distinctFamilyProducts H) ∧
    (∀ l : List ι, (∀ i, i ∈ l) → (↑(⨆ i, H i) : Set G) = familySetProduct H l) := by
  refine ⟨fun _ _ p => familyProductByAdjacentSwaps H swap p,
    finiteFamilyJoinByBuildingPairs H swap, familyJoinByDirectedUnion H swap, ?_⟩
  intro l covers
  have same : (⨆ i, H i) = ⨆ i : {i // i ∈ l}, H i.val := by
    apply le_antisymm
    · exact iSup_le (fun i => le_iSup (fun j : {i // i ∈ l} => H j.val) ⟨i, covers i⟩)
    · exact iSup_le (fun i => le_iSup H i.val)
  rw [same, finiteFamilyJoinByBuildingPairs H swap l]

end Arche.Lessons.Cosets.Statements.JoinOfPermutingFamily
