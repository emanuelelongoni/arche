import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Board

/-! The four short words on seven, eight or nine places. Each equality of permutations
is checked point by point, then transported to the given places by a group homomorphism. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Small

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks Board FirstEar
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {x y a b a₁ a₂ b₁ b₂ c₁ c₂ c₃ c₄ : V} {c : List V}

def put (l : List V) (nd : l.Nodup) : Perm (Fin l.length) →* Perm V :=
  ofSubtype.comp (Equiv.permCongrHom (nd.getEquiv l)).toMonoidHom

lemma put_swap {l : List V} (nd : l.Nodup) (i j : Fin l.length) :
    put l nd (swap i j) = swap (l.get i) (l.get j) := by
  let e := nd.getEquiv l
  have eq : e.permCongr (swap i j) = swap (e i) (e j) := by
    ext z
    rw [Equiv.permCongr_apply, e.injective.map_swap, e.apply_symm_apply]
  change ofSubtype (e.permCongr (swap i j)) = _
  rw [eq,ofSubtype_swap_eq]
  rfl

lemma put_round {l : List V} (nd : l.Nodup) (r : List (Fin l.length)) :
    put l nd r.formPerm = (r.map l.get).formPerm := by
  induction r with
  | nil => simp
  | cons i r ih =>
    cases r with
    | nil => simp
    | cons j r =>
      rw [List.formPerm_cons_cons, map_mul,put_swap,ih]
      simp only [List.map_cons,List.formPerm_cons_cons]

lemma two_short (h : Routes G x y [a] [b] c) :
    HasThree (loops G x) (board y [a] [b] c) := by
  have m := available (swapAB h)
  have d := h.distinct
  simp at d
  refine ⟨b,by simp [board],y,by simp [board],a,by simp [board],
    by grind, by grind, by grind, ?_⟩
  simpa [trip,cyc] using m

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

lemma word123 :
    (([4,5,6,0,1] : List (Fin 7)).formPerm⁻¹ *
      ([2,3,0,1] : List (Fin 7)).formPerm⁻¹) ^ 4 =
      ([2,0,3] : List (Fin 7)).formPerm := by
  ext i
  fin_cases i <;> decide +kernel

lemma short123 (h : Routes G x y [a₁] [b₁,b₂] [c₁,c₂,c₃]) :
    HasThree (loops G x) (board y [a₁] [b₁,b₂] [c₁,c₂,c₃]) := by
  have d : [y,a₁,b₁,b₂,c₁,c₂,c₃].Nodup := h.distinct.tail
  let M := (loops G x).comap (put _ d)
  have p : ([2,3,0,1] : List (Fin 7)).formPerm ∈ M := by
    change put _ d ([2,3,0,1] : List (Fin 7)).formPerm ∈ loops G x
    erw [put_round]
    exact available (swapAB h)
  have r : ([4,5,6,0,1] : List (Fin 7)).formPerm ∈ M := by
    change put _ d ([4,5,6,0,1] : List (Fin 7)).formPerm ∈ loops G x
    erw [put_round]
    exact available (rotate_routes (rotate_routes h))
  have m := M.pow_mem (M.mul_mem (M.inv_mem r) (M.inv_mem p)) 4
  rw [word123] at m
  change put _ d ([2,0,3] : List (Fin 7)).formPerm ∈ loops G x at m
  erw [put_round] at m
  have k : [b₁,y,b₂].formPerm ∈ loops G x := m
  simp at d
  refine ⟨b₁,by simp [board],y,by simp [board],b₂,by simp [board],
    by grind,by grind,by grind,?_⟩
  simpa [cyc] using k

lemma word222 :
    (([3,4,0,6,5] : List (Fin 7)).formPerm ^ 2 *
      ([3,4,0,2,1] : List (Fin 7)).formPerm) ^ 2 =
      ([1,2,0] : List (Fin 7)).formPerm := by
  ext i
  fin_cases i <;> decide +kernel

lemma short222 (h : Routes G x y [a₁,a₂] [b₁,b₂] [c₁,c₂]) :
    HasThree (loops G x) (board y [a₁,a₂] [b₁,b₂] [c₁,c₂]) := by
  have d : [y,a₁,a₂,b₁,b₂,c₁,c₂].Nodup := h.distinct.tail
  let M := (loops G x).comap (put _ d)
  have p : ([3,4,0,2,1] : List (Fin 7)).formPerm ∈ M := by
    change put _ d ([3,4,0,2,1] : List (Fin 7)).formPerm ∈ loops G x
    erw [put_round]
    exact available (swapAB h)
  have q : ([3,4,0,6,5] : List (Fin 7)).formPerm ∈ M := by
    change put _ d ([3,4,0,6,5] : List (Fin 7)).formPerm ∈ loops G x
    erw [put_round]
    exact available (rotate_routes h)
  have m := M.pow_mem (M.mul_mem (M.pow_mem q 2) p) 2
  rw [word222] at m
  change put _ d ([1,2,0] : List (Fin 7)).formPerm ∈ loops G x at m
  erw [put_round] at m
  have k : [a₁,a₂,y].formPerm ∈ loops G x := m
  simp at d
  refine ⟨a₁,by simp [board],a₂,by simp [board],y,by simp [board],
    by grind,by grind,by grind,?_⟩
  simpa [cyc] using k

lemma word223 :
    (([3,4,0,7,6,5] : List (Fin 8)).formPerm ^ 2 *
      ([3,4,0,2,1] : List (Fin 8)).formPerm) ^ 5 =
      ([1,2,0] : List (Fin 8)).formPerm := by
  ext i
  fin_cases i <;> decide +kernel

lemma short223 (h : Routes G x y [a₁,a₂] [b₁,b₂] [c₁,c₂,c₃]) :
    HasThree (loops G x) (board y [a₁,a₂] [b₁,b₂] [c₁,c₂,c₃]) := by
  have d : [y,a₁,a₂,b₁,b₂,c₁,c₂,c₃].Nodup := h.distinct.tail
  let M := (loops G x).comap (put _ d)
  have p : ([3,4,0,2,1] : List (Fin 8)).formPerm ∈ M := by
    change put _ d ([3,4,0,2,1] : List (Fin 8)).formPerm ∈ loops G x
    erw [put_round]
    exact available (swapAB h)
  have q : ([3,4,0,7,6,5] : List (Fin 8)).formPerm ∈ M := by
    change put _ d ([3,4,0,7,6,5] : List (Fin 8)).formPerm ∈ loops G x
    erw [put_round]
    exact available (rotate_routes h)
  have m := M.pow_mem (M.mul_mem (M.pow_mem q 2) p) 5
  rw [word223] at m
  change put _ d ([1,2,0] : List (Fin 8)).formPerm ∈ loops G x at m
  erw [put_round] at m
  have k : [a₁,a₂,y].formPerm ∈ loops G x := m
  simp at d
  refine ⟨a₁,by simp [board],a₂,by simp [board],y,by simp [board],
    by grind,by grind,by grind,?_⟩
  simpa [cyc] using k

lemma word224 :
    (([5,6,7,8,0,2,1] : List (Fin 9)).formPerm *
      ([3,4,0,8,7,6,5] : List (Fin 9)).formPerm⁻¹ *
      ([5,6,7,8,0,2,1] : List (Fin 9)).formPerm⁻¹ *
      ([3,4,0,8,7,6,5] : List (Fin 9)).formPerm *
      ([3,4,0,2,1] : List (Fin 9)).formPerm) ^ 2 =
      ([1,2,3] : List (Fin 9)).formPerm := by
  ext i
  fin_cases i <;> decide +kernel

lemma short224 (h : Routes G x y [a₁,a₂] [b₁,b₂] [c₁,c₂,c₃,c₄]) :
    HasThree (loops G x) (board y [a₁,a₂] [b₁,b₂] [c₁,c₂,c₃,c₄]) := by
  have d : [y,a₁,a₂,b₁,b₂,c₁,c₂,c₃,c₄].Nodup := h.distinct.tail
  let M := (loops G x).comap (put _ d)
  have p : ([3,4,0,2,1] : List (Fin 9)).formPerm ∈ M := by
    change put _ d ([3,4,0,2,1] : List (Fin 9)).formPerm ∈ loops G x
    erw [put_round]
    exact available (swapAB h)
  have q : ([3,4,0,8,7,6,5] : List (Fin 9)).formPerm ∈ M := by
    change put _ d ([3,4,0,8,7,6,5] : List (Fin 9)).formPerm ∈ loops G x
    erw [put_round]
    exact available (rotate_routes h)
  have r : ([5,6,7,8,0,2,1] : List (Fin 9)).formPerm ∈ M := by
    change put _ d ([5,6,7,8,0,2,1] : List (Fin 9)).formPerm ∈ loops G x
    erw [put_round]
    exact available (rotate_routes (rotate_routes h))
  have m := M.pow_mem (M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem r (M.inv_mem q)) (M.inv_mem r)) q) p) 2
  rw [word224] at m
  change put _ d ([1,2,3] : List (Fin 9)).formPerm ∈ loops G x at m
  erw [put_round] at m
  have k : [a₁,a₂,b₁].formPerm ∈ loops G x := m
  simp at d
  refine ⟨a₁,by simp [board],a₂,by simp [board],b₁,by simp [board],
    by grind,by grind,by grind,?_⟩
  simpa [cyc] using k

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Small
