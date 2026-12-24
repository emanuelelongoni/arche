import Mathlib
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.Statements.JoinOfPermutingFamily

open Arche.Lessons.Cosets.SubgroupProducts (familySetProduct familyProductAppend familyProductOne familyProductContains familyProductInside familyProductByAdjacentSwaps familyProductOfSublist familyProductBySupport distinctFamilyProducts familyJoinByDirectedUnion)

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
