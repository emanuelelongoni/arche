import Mathlib

namespace Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Finitary

variable {ι G : Type*} [Group G] (H : ι → Subgroup G)

/-- Letters carry their index. Inverses need no extra symbols since each
factor is already a subgroup, as used by Subgroup.iSup_induction. -/
private lemma word {x : G} (hx : x ∈ ⨆ i, H i) :
    ∃ w : List (Σ i, H i), (w.map fun a => a.2.val).prod = x := by
  refine Subgroup.iSup_induction H (C := fun y => ∃ w : List (Σ i, H i), (w.map fun a => a.2.val).prod = y) hx ?_ ⟨[],rfl⟩ ?_
  · exact fun i y hy => ⟨[⟨i,⟨y,hy⟩⟩],by simp⟩
  · intro x y hx hy
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u ++ v, by rw [List.map_append,List.prod_append]⟩

lemma finite_support (j : ι) {x : G} (hx : x ∈ ⨆ i, ⨆ (_ : i ≠ j), H i) :
    ∃ F : Finset ι, j ∉ F ∧ x ∈ ⨆ i ∈ F, H i := by
  classical
  have h : x ∈ ⨆ i : {i // i ≠ j}, H i.val := by
    rw [iSup_subtype]; exact hx
  obtain ⟨w,rfl⟩ := word (fun i : {i // i ≠ j} => H i.val) h
  let F := (w.map fun a => a.1.val).toFinset
  refine ⟨F,?_,?_⟩
  · intro hj
    obtain ⟨a,_,ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact a.1.property ha
  · apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have hi : a.1.val ∈ F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact (le_iSup₂_of_le a.1.val hi le_rfl : H a.1.val ≤ ⨆ i ∈ F, H i) a.2.property

theorem finitary :
    ((∀ j, H j ⊓ (⨆ i, ⨆ (_ : i ≠ j), H i) = ⊥) ↔
      ∀ (F : Finset ι) (j : ι), j ∉ F → H j ⊓ (⨆ i ∈ F, H i) = ⊥) ∧
    (iSupIndep H ↔ ∀ F : Finset ι, iSupIndep (fun i : F => H i.val)) := by
  classical
  have key : iSupIndep H ↔ ∀ (F : Finset ι) (j : ι), j ∉ F → H j ⊓ (⨆ i ∈ F, H i) = ⊥ := by
    constructor
    · intro hi F j hj
      apply disjoint_iff.mp
      refine (hi j).mono_right (iSup₂_le fun i h => ?_)
      exact le_iSup₂_of_le i (show i ≠ j from fun e => hj (e ▸ h)) le_rfl
    · intro h j
      rw [Subgroup.disjoint_def]
      intro x hx hy
      obtain ⟨F,hj,hF⟩ := finite_support H j hy
      exact Subgroup.disjoint_def.mp (disjoint_iff.mpr (h F j hj)) hx hF
  refine ⟨by simpa only [iSupIndep_def,disjoint_iff] using key,?_⟩
  rw [key]
  constructor
  · intro h F j
    have d := disjoint_iff.mpr (h (F.erase j.val) j.val (Finset.notMem_erase _ _))
    refine d.mono_right (iSup₂_le fun i hij => ?_)
    exact le_iSup₂_of_le i.val (Finset.mem_erase.mpr ⟨fun he => hij (Subtype.ext he),i.property⟩) le_rfl
  · intro h F j hj
    let j' : ↥(insert j F) := ⟨j,Finset.mem_insert_self _ _⟩
    apply disjoint_iff.mp
    refine (h (insert j F) j').mono_right (iSup₂_le fun i hi => ?_)
    let i' : ↥(insert j F) := ⟨i,Finset.mem_insert_of_mem hi⟩
    have ne : i' ≠ j' := fun e => hj ((show i = j from congrArg Subtype.val e) ▸ hi)
    exact le_iSup₂_of_le i' ne le_rfl

end Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Finitary
