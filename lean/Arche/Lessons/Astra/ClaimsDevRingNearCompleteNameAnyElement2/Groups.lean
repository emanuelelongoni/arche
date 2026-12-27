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
  rw [h, finrank_top, Set.toFinset_card, Set.fintypeCard_coe, hs] at b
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

