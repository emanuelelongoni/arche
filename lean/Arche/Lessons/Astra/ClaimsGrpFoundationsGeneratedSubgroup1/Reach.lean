import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup1.Reach
open AddSubgroup
abbrev Board := ℤ × ℤ

lemma spans (H : AddSubgroup Board) (east : (1,0) ∈ H) (north : (0,1) ∈ H) : H = ⊤ := by
  apply top_le_iff.mp
  rintro ⟨x,y⟩ _
  simpa [Prod.smul_mk,zsmul_eq_mul] using H.add_mem (H.zsmul_mem east x) (H.zsmul_mem north y)

def jumps : Set Board := {z | (|z.1| = 4 ∧ |z.2| = 1) ∨ (|z.1| = 1 ∧ |z.2| = 4)}

def reachable : AddSubgroup Board where
  carrier := {d | ∃ l : List Board, (∀ v ∈ l, v ∈ jumps) ∧ l.sum = d}
  zero_mem' := ⟨[],by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨l,hl,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨l ++ k, fun v hv => (List.mem_append.mp hv).elim (hl v) (hk v), List.sum_append⟩
  neg_mem' := by
    rintro _ ⟨l,hl,rfl⟩
    refine ⟨l.map Neg.neg,?_,by induction l <;> simp_all [add_comm]⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simpa [jumps] using hl y hy

theorem giraffe :
    AddSubgroup.closure jumps = ⊤ ∧ (∀ x y : Board, ∃ l : List Board, (∀ v ∈ l, v ∈ jumps) ∧ x+l.sum = y) ∧
    ((1,4) : Board) + (1,-4) = (2,0) ∧ ((4,1) : Board) - (2,0) - (2,0) = (0,1) ∧
    ((4,1) : Board) + (-4,1) = (0,2) ∧ ((1,4) : Board) - (0,2) - (0,2) = (1,0) := by
  let H := AddSubgroup.closure jumps
  have a : (1,4) ∈ H := AddSubgroup.subset_closure (by simp [jumps])
  have b : (1,-4) ∈ H := AddSubgroup.subset_closure (by simp [jumps])
  have c : (4,1) ∈ H := AddSubgroup.subset_closure (by simp [jumps])
  have d : (-4,1) ∈ H := AddSubgroup.subset_closure (by simp [jumps])
  have u : (0,2) ∈ H := H.add_mem c d
  have r : (2,0) ∈ H := H.add_mem a b
  have all := spans H (H.sub_mem (H.sub_mem a u) u) (H.sub_mem (H.sub_mem c r) r)
  refine ⟨all,?_,by decide,by decide,by decide,by decide⟩
  have le : H ≤ reachable := (AddSubgroup.closure_le _).mpr fun v hv =>
    ⟨[v],by simpa using hv,by simp⟩
  intro x y
  obtain ⟨l,hl,e⟩ := le (show y-x ∈ H by rw [all]; trivial)
  exact ⟨l,hl,by rw [e,add_sub_cancel]⟩

def thirds : AddSubgroup Board where
  carrier := {p | 3 ∣ p.1 + p.2}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h k
    change 3 ∣ x+y at h
    change 3 ∣ u+v at k
    change 3 ∣ x+u+(y+v)
    omega
  neg_mem' := by
    rintro ⟨x,y⟩ h
    change 3 ∣ x+y at h
    change 3 ∣ -x + -y
    omega

theorem two_pairs :
    AddSubgroup.closure ({(1,0),(1,1)} : Set Board) = ⊤ ∧
    AddSubgroup.closure ({(2,1),(1,1)} : Set Board) = ⊤ ∧
    AddSubgroup.closure ({(2,1),(1,2)} : Set Board) ≠ ⊤ ∧
    AddSubgroup.closure ({(2,0),(3,0),(0,1)} : Set Board) = ⊤ ∧
    AddSubgroup.closure ({(2,1),(1,2)} : Set Board) ≤ thirds ∧ (1,0) ∉ thirds ∧
    ((1,1) : Board) - (1,0) = (0,1) ∧ ((2,1) : Board) - (1,1) = (1,0) ∧
    ((3,0) : Board) - (2,0) = (1,0) := by
  have le : AddSubgroup.closure ({(2,1),(1,2)} : Set Board) ≤ thirds := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (rfl|rfl)
    · exact (by decide : (3:ℤ) ∣ 2+1)
    · exact (by decide : (3:ℤ) ∣ 1+2)
  have miss : (1,0) ∉ thirds := by exact (by decide : ¬ (3:ℤ) ∣ 1+0)
  refine ⟨?_,?_,fun e => miss (le (by rw [e]; trivial)),?_,le,miss,by decide,by decide,by decide⟩
  · let H := AddSubgroup.closure ({(1,0),(1,1)} : Set Board)
    have a : (1,0) ∈ H := AddSubgroup.subset_closure (by simp)
    have b : (1,1) ∈ H := AddSubgroup.subset_closure (by simp)
    exact spans H a (H.sub_mem b a)
  · let H := AddSubgroup.closure ({(2,1),(1,1)} : Set Board)
    have a : (2,1) ∈ H := AddSubgroup.subset_closure (by simp)
    have b : (1,1) ∈ H := AddSubgroup.subset_closure (by simp)
    have c : (1,0) ∈ H := H.sub_mem a b
    exact spans H c (H.sub_mem b c)
  · let H := AddSubgroup.closure ({(2,0),(3,0),(0,1)} : Set Board)
    have a : (2,0) ∈ H := AddSubgroup.subset_closure (by simp)
    have b : (3,0) ∈ H := AddSubgroup.subset_closure (by simp)
    exact spans H (H.sub_mem b a) (AddSubgroup.subset_closure (by simp))

theorem remainders_thirty :
    Nat.card (AddSubgroup.closure ({8,12} : Set (ZMod 30))) = 15 ∧
    AddSubgroup.closure ({8,12} : Set (ZMod 30)) = zmultiples 2 ∧
    (4:ℕ) • (8:ZMod 30) = 2 := by
  have e : AddSubgroup.closure ({8,12} : Set (ZMod 30)) = zmultiples 2 := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ (rfl|rfl)
      · exact ⟨4,by decide⟩
      · exact ⟨6,by decide⟩
    · apply zmultiples_le.mpr
      rw [← show (4:ℕ) • (8:ZMod 30) = 2 by decide]
      exact nsmul_mem (AddSubgroup.subset_closure (by simp)) _
  refine ⟨?_,e,by decide⟩
  rw [e,Nat.card_zmultiples]
  change addOrderOf ((2:ℕ) : ZMod 30) = 15
  rw [ZMod.addOrderOf_coe _ (by decide)]
  decide

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup1.Reach
