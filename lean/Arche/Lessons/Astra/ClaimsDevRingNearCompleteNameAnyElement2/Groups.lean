import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Groups

open Module

abbrev F := ZMod 2
abbrev A := ZMod 4 × ZMod 9
abbrev B := ZMod 4 × ZMod 6
abbrev C := ZMod 6 × ZMod 10 × ZMod 15
abbrev D := ZMod 2 × ZMod 2 × ZMod 6

lemma lower {G V : Type} [AddCommGroup G] [Finite G]
    [AddCommGroup V] [Finite V] [Module F V] (f : G →+ V)
    (hf : Function.Surjective f) : finrank F V ≤ AddGroup.rank G := by
  obtain ⟨s, hs, ht⟩ := AddGroup.rank_spec V
  have h : Submodule.span F (s : Set V) = ⊤ := by
    rw [← Submodule.toAddSubgroup_eq_top, eq_top_iff, ← ht]
    exact AddSubgroup.closure_le _ |>.mpr Submodule.subset_span
  have b := finrank_span_le_card (R := F) (s : Set V)
  rw [h, finrank_top, Set.toFinset_card] at b
  change finrank F V ≤ Fintype.card ↥s at b
  rw [Fintype.card_coe, hs] at b
  exact b.trans (AddGroup.rank_le_of_surjective f hf)

def red {n : ℕ} (h : 2 ∣ n) := (ZMod.castHom h F).toAddMonoidHom

lemma onto {n : ℕ} (h : 2 ∣ n) : Function.Surjective (red h) :=
  ZMod.ringHom_surjective _

lemma pair {m n : ℕ} [NeZero m] [NeZero n] (H : AddSubgroup (ZMod m × ZMod n))
    (x : (1,0) ∈ H) (y : (0,1) ∈ H) : H = ⊤ := by
  rw [H.eq_top_iff']
  rintro ⟨a,b⟩
  simpa [Prod.smul_mk, nsmul_eq_mul] using H.add_mem (H.nsmul_mem x a.val) (H.nsmul_mem y b.val)

lemma triple {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (H : AddSubgroup (ZMod m × ZMod n × ZMod p))
    (x : (1,0,0) ∈ H) (y : (0,1,0) ∈ H) (z : (0,0,1) ∈ H) : H = ⊤ := by
  rw [H.eq_top_iff']
  rintro ⟨a,b,c⟩
  simpa [Prod.smul_mk, nsmul_eq_mul] using
    H.add_mem (H.nsmul_mem x a.val) (H.add_mem (H.nsmul_mem y b.val) (H.nsmul_mem z c.val))

lemma first : AddGroup.rank A = 1 := by
  have : Nontrivial A := ⟨(0,0),(1,0),by decide⟩
  refine le_antisymm ?_ (AddGroup.rank_pos A)
  let s : Finset A := {(1,1)}
  let H := AddSubgroup.closure (s : Set A)
  have h : (1,1) ∈ H := AddSubgroup.subset_closure (by simp [s])
  have x := H.nsmul_mem h 9
  have y := H.nsmul_mem h 28
  rw [show 9 • ((1,1):A) = (1,0) by decide] at x
  rw [show 28 • ((1,1):A) = (0,1) by decide] at y
  exact (AddGroup.rank_le (S := s) (pair H x y)).trans (by decide)

lemma second : AddGroup.rank B = 2 := by
  apply le_antisymm
  · let s : Finset B := {(1,0),(0,1)}
    refine (AddGroup.rank_le (S := s) ?_).trans (by decide)
    apply pair <;> exact AddSubgroup.subset_closure (by simp [s])
  let f := (red (by decide : 2 ∣ 4)).prodMap (red (by decide : 2 ∣ 6))
  have h : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := onto (by decide : 2 ∣ 4) a
    obtain ⟨v,hv⟩ := onto (by decide : 2 ∣ 6) b
    exact ⟨(u,v),Prod.ext hu hv⟩
  simpa [finrank_prod] using lower f h

lemma third : AddGroup.rank C = 2 := by
  apply le_antisymm
  · let s : Finset C := {(1,0,1),(0,1,1)}
    let H := AddSubgroup.closure (s : Set C)
    have u : (1,0,1) ∈ H := AddSubgroup.subset_closure (by simp [s])
    have v : (0,1,1) ∈ H := AddSubgroup.subset_closure (by simp [s])
    have z := H.add_mem (H.nsmul_mem u 6) (H.nsmul_mem v 10)
    rw [show 6 • ((1,0,1):C) + 10 • ((0,1,1):C) = (0,0,1) by decide] at z
    have x := H.sub_mem u z
    have y := H.sub_mem v z
    rw [show ((1,0,1):C) - (0,0,1) = (1,0,0) by decide] at x
    rw [show ((0,1,1):C) - (0,0,1) = (0,1,0) by decide] at y
    exact (AddGroup.rank_le (S := s) (triple H x y z)).trans (by decide)
  let f := (red (by decide : 2 ∣ 6)).prodMap
    ((red (by decide : 2 ∣ 10)).comp (AddMonoidHom.fst (ZMod 10) (ZMod 15)))
  have h : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := onto (by decide : 2 ∣ 6) a
    obtain ⟨v,hv⟩ := onto (by decide : 2 ∣ 10) b
    exact ⟨(u,v,0),Prod.ext hu hv⟩
  simpa [finrank_prod] using lower f h

lemma fourth : AddGroup.rank D = 3 := by
  apply le_antisymm
  · let s : Finset D := {(1,0,0),(0,1,0),(0,0,1)}
    refine (AddGroup.rank_le (S := s) ?_).trans (by decide)
    apply triple <;> exact AddSubgroup.subset_closure (by simp [s])
  let f := (AddMonoidHom.id F).prodMap ((AddMonoidHom.id F).prodMap (red (by decide : 2 ∣ 6)))
  have h : Function.Surjective f := by
    rintro ⟨a,b,c⟩
    obtain ⟨u,hu⟩ := onto (by decide : 2 ∣ 6) c
    exact ⟨(a,b,u),Prod.ext rfl (Prod.ext rfl hu)⟩
  simpa [finrank_prod] using lower f h

theorem certificate :
    AddGroup.rank A = 1 ∧ AddGroup.rank B = 2 ∧
    AddGroup.rank C = 2 ∧ AddGroup.rank D = 3 :=
  ⟨first,second,third,fourth⟩

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Groups
