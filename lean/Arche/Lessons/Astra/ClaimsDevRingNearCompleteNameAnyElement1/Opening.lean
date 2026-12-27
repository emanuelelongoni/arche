import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Opening

abbrev R := Zsqrtd (-5)
def u : R := ⟨1,1⟩
def v : R := ⟨1,-1⟩
def J (a : R) : Ideal R := Ideal.span {a,u}

lemma fst (a : R) : a ∈ J a := Ideal.subset_span (by simp)
lemma snd (a : R) : u ∈ J a := Ideal.subset_span (by simp)

lemma compare (a b : R) (ha : a ∈ J b) : J a ≤ J b := by
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact ha
  · exact Set.mem_singleton_iff.mp h ▸ snd b

lemma norm : v*u = 6 := by decide

theorem certificate : J 1000 = J 2 ∧ J 6 ≠ J 2 := by
  constructor
  · apply le_antisymm
    · apply compare
      rw [show (1000 : R) = 500*2 by decide]
      exact Ideal.mul_mem_left _ _ (fst _)
    · apply compare
      have h : (6 : R) ∈ J 1000 := norm ▸ Ideal.mul_mem_left _ v (snd 1000)
      rw [show (2 : R) = 167*6-1000 by decide]
      exact (J 1000).sub_mem (Ideal.mul_mem_left _ _ h) (fst _)
  · let f : R →+* ZMod 3 := Zsqrtd.lift (d := -5) ⟨2,by decide⟩
    have h : J 6 ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;> decide +revert
    intro e
    have bad := h (e.symm ▸ fst 2 : (2 : R) ∈ J 6)
    rw [RingHom.mem_ker] at bad
    exact (by decide : (2 : ZMod 3) ≠ 0) (by simpa only [map_ofNat] using bad)

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Opening
