import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Blocks

/-! Turn the double transposition. When the two moved triples on the long cycle are
disjoint the square of the product is a three-cycle. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Turn

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {L : Subgroup (Perm V)} {S : Set V} {x y a c d z t : V} {l : List V}

lemma crossed (h : [a,c,d,x,y,z,t].Nodup) :
    (swap a c * swap x y * (swap a d * swap z t)) ^ 2 = cyc d a c := by
  simp at h
  have hc : Commute (swap a c) (swap x y) := (disjoint_swap_swap (by simp; grind)).commute
  have hd : Commute (swap a d) (swap x y) := (disjoint_swap_swap (by simp; grind)).commute
  have he : Commute (swap a c) (swap z t) := (disjoint_swap_swap (by simp; grind)).commute
  have hf : Commute (swap a d) (swap z t) := (disjoint_swap_swap (by simp; grind)).commute
  have hg : Commute (swap x y) (swap z t) := (disjoint_swap_swap (by simp; grind)).commute
  have comm := (hc.mul_left hd).mul_right (he.mul_left hf)
  rw [hd.symm.mul_mul_mul_comm,comm.mul_pow,hg.mul_pow,pow_two (swap x y),swap_mul_self,
    pow_two (swap z t),swap_mul_self,one_mul,mul_one,pow_two]
  ext w
  simp only [cyc,Perm.mul_apply,swap_apply_def]
  grind

lemma turn {f : Perm V} (h : swap a c * swap x y ∈ L) (hf : f ∈ L) (hfa : f a = a)
    (hd : [a,c,f c,x,y,f x,f y].Nodup) (ha : a ∈ S) (hc : c ∈ S) (hd' : f c ∈ S) :
    HasThree L S := by
  have m := conj_mem hf h
  rw [← mul_assoc f,mul_swap_eq_swap_mul f a c, mul_assoc (swap (f a) (f c)),
    mul_swap_eq_swap_mul f x y, ← mul_assoc (swap (f a) (f c)), mul_inv_cancel_right, hfa] at m
  have n := L.pow_mem (L.mul_mem h m) 2
  rw [crossed hd] at n
  simp at hd
  exact ⟨_,hd',_,ha,_,hc,by grind,by grind,by grind,n⟩

/-- Zero-based indices. The two initial places have indices 0 and 1, the place
on the third way has index k. -/
def Shift (m k j : ℕ) : Prop :=
  2 ≤ k ∧ k < m ∧ 2 ≤ j ∧ j + 1 < m ∧ j ≠ k ∧ j + 1 ≠ k ∧
  k + j ≠ m ∧ k + j ≠ m + 1

omit [DecidableEq V] in
lemma positions {m k j : ℕ} (h : Shift m k j) :
    [k,(k+j)%m,0,1,(0+j)%m,(1+j)%m].Nodup := by
  unfold Shift at h
  rw [Nat.mod_eq_of_lt (by omega : 0+j < m), Nat.mod_eq_of_lt (by omega : 1+j < m)]
  by_cases e : k+j < m
  · rw [Nat.mod_eq_of_lt e]
    simp
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt e), Nat.mod_eq_of_lt (by omega : k+j-m < m)]
    simp
    omega

lemma shift_nd {k j : ℕ} (hl : l.Nodup) (h : Shift l.length k j)
    (o : 0 < l.length) (i : 1 < l.length) (e : k < l.length) :
    [l[k], (l.formPerm ^ j) l[k], l[0], l[1], (l.formPerm ^ j) l[0], (l.formPerm ^ j) l[1]].Nodup := by
  rw [List.formPerm_pow_apply_getElem _ hl,List.formPerm_pow_apply_getElem _ hl,
    List.formPerm_pow_apply_getElem _ hl]
  simpa only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    hl.getElem_inj_iff] using positions h

lemma on_cycle {k j : ℕ} (hl : l.Nodup) (h : Shift l.length k j)
    (o : 0 < l.length) (i : 1 < l.length) (e : k < l.length)
    (fresh : a ∉ l) (ha : a ∈ S) (sub : ∀ z ∈ l, z ∈ S)
    (hf : l.formPerm ∈ L) (hd : swap a l[k] * swap l[0] l[1] ∈ L) :
    HasThree L S := by
  let f := l.formPerm ^ j
  have hfa : f a = a := by
    change (l.formPerm ^ j) a = a
    clear h f
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply,ih, List.formPerm_apply_of_notMem fresh]
  have fij (y) (hy : y ∈ l) : f y ∈ l := by
    obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hy
    dsimp [f]
    rw [List.formPerm_pow_apply_getElem _ hl]
    exact List.getElem_mem _
  have miss (y) (hy : y ∈ l) : a ≠ y := by rintro rfl; contradiction
  refine turn hd (L.pow_mem hf j) hfa (List.nodup_cons.mpr ⟨?_,shift_nd hl h o i e⟩)
    ha (sub _ (List.getElem_mem e)) (sub _ (fij _ (List.getElem_mem e)))
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨miss _ (List.getElem_mem e),miss _ (fij _ (List.getElem_mem e)),
    miss _ (List.getElem_mem o),miss _ (List.getElem_mem i),miss _ (fij _ (List.getElem_mem o)),
    miss _ (fij _ (List.getElem_mem i))⟩

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Turn
