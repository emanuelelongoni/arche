import Arche.Lessons.Simplicial.Skeleton
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim2.Holes
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Skeleton
noncomputable section

theorem four_of_six (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (H ℤ (sk 6 3) false (n+1)) ↔ n = 3 := by
  obtain ⟨vanish,⟨b⟩⟩ := skeleton ℤ (n := 6) 3 (by decide)
  cases n with
  | zero => omega
  | succ n =>
    constructor
    · intro h
      by_contra ne
      have : Subsingleton (H ℤ (sk 6 3) false (n+1+1)) := vanish _ (by omega)
      exact not_nontrivial _ h
    · intro e
      rw [e]
      exact ⟨0, b ⟨0,by decide⟩,(b.ne_zero _).symm⟩

abbrev Shell := sk 4 2
abbrev w (l : List (Fin 4)) := word ℤ l

theorem borders :
    w [0,1] + w [1,2] + w [2,0] ∈ B ℤ Shell false 2 ∧
    w [1,2,3] - w [0,2,3] + w [0,1,3] - w [0,1,2] ∉ B ℤ Shell false 3 ∧
    w [0] - w [1] ∈ B ℤ Shell false 1 ∧
    w [0] + w [1] ∉ B ℤ Shell false 1 := by
  have dv (i : Fin 4) : d ℤ (vtx ℤ i) = 1 := by simpa using d_join ℤ i 1
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨w [0,1,2],gen ℤ (K := Shell) (l := [0,1,2]) (by change ([0,1,2] : List (Fin 4)).toFinset.card ≤ 3; decide),?_⟩
    change d ℤ (w [0,1,2]) = _
    have sw : vtx ℤ (2:Fin 4) * vtx ℤ 0 = -(vtx ℤ 0 * vtx ℤ 2) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp only [w,word,d_join,dv,mul_sub,mul_one,sw]
    abel
  · have h : d ℤ (w [0,1,2,3]) = w [1,2,3] - w [0,2,3] + w [0,1,3] - w [0,1,2] := by
      simp only [w,word,d_join,d_one,mul_zero,sub_zero,mul_sub]
      abel
    rw [← h,B,high ℤ 2 (show 2+1 < 3+1 by decide),Submodule.map_bot,Submodule.mem_bot]
    intro z
    have e := d_join ℤ (0:Fin 4) (w [0,1,2,3])
    rw [z,mul_zero,sub_zero,← word,word_zero ℤ (by decide),map_zero] at e
    have q := oriented ℤ (l := [(0:Fin 4),1,2,3]) (by decide)
    unfold w at e
    rcases q with q|q
    · exact (basis ℤ).ne_zero _ (e.trans q).symm
    · exact (neg_ne_zero.mpr ((basis ℤ).ne_zero _)) (e.trans q).symm
  · refine ⟨w [1,0],gen ℤ (K := Shell) (l := [1,0]) (by change ([1,0] : List (Fin 4)).toFinset.card ≤ 3; decide),?_⟩
    change d ℤ (w [1,0]) = _
    simp [w,word,d_join,dv]
  · rintro ⟨x,_,hx⟩
    change d ℤ x = _ at hx
    have h : d ℤ (w [0] + w [1]) = 0 := by
      rw [← hx]
      exact CliffordAlgebra.contractLeft_contractLeft _ _
    simp only [w,word,mul_one,map_add,dv] at h
    have y := congrArg ((basis ℤ (V := Fin 4)).repr) h
    have u : (1:E ℤ (Fin 4)) = basis ℤ ∅ := by
      rw [canonical]
      have : ordered (∅ : Finset (Fin 4)) = [] := by simp [ordered]
      rw [this,word]
    rw [map_add,map_zero,u,Module.Basis.repr_self] at y
    have e := DFunLike.congr_fun y ∅
    norm_num at e
end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim2.Holes
