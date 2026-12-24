import Mathlib
import Arche.Lessons.MarkovChains.ReturnTimes

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Trees
open HittingFinite (Chain Reach)
open ReturnTimes (Stationary normalize reduceClass)

variable {S : Type} [Fintype S] [DecidableEq S]

variable (C : Chain S)

open Function
open scoped Classical

def Root (f : S → S) (x : S) := ∀ u, ∃ n : ℕ, f^[n] u = x

omit [Fintype S] in
lemma changeArrow (f : S → S) (x z : S) (h : Root f x) :
    Root (update f x z) x := by
  intro u
  obtain ⟨n,hn⟩ := h u
  induction n generalizing u with
  | zero => exact ⟨0,hn⟩
  | succ n ih =>
    by_cases hu : u = x
    · exact ⟨0,hu⟩
    rw [iterate_succ_apply] at hn
    obtain ⟨m,hm⟩ := ih _ hn
    exact ⟨m+1, by rw [iterate_succ_apply,update_of_ne hu,hm]⟩

omit [Fintype S] [DecidableEq S] in
lemma predecessor (f : S → S) (y : S) :
    Root f y ↔ ∃! x, Root f x ∧ f x = y := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h (f y)
    let x := f^[n] y
    have edge : f x = y := by
      unfold x
      rw [← iterate_succ_apply' f n y,iterate_succ_apply,hn]
    refine ⟨x,⟨fun z => ?_,edge⟩,fun w hw => ?_⟩
    · obtain ⟨k,hk⟩ := h z
      exact ⟨n+k,by rw [iterate_add_apply,hk]⟩
    obtain ⟨m,hm⟩ := hw.1 y
    have loop1 : f^[n+1] y = y := by rw [iterate_succ_apply,hn]
    have loop2 : f^[m+1] y = y := by rw [iterate_succ_apply',hm,hw.2]
    calc
      w = f^[m+(n+1)] y := by rw [iterate_add_apply,loop1,hm]
      _ = f^[n+(m+1)] y := by rw [show m+(n+1) = n+(m+1) by omega]
      _ = x := by rw [iterate_add_apply,loop2]
  · rintro ⟨x,⟨h,edge⟩,_⟩ z
    obtain ⟨n,hn⟩ := h z
    exact ⟨n+1,by rw [iterate_succ_apply',hn,edge]⟩

/-- Store a deleted arrow as the placeholder x ↦ x. -/
def trees (x : S) := univ.filter (fun f : S → S => Root f x ∧ f x = x)
def weight (f : S → S) := ∏ u, C.p u (f u)
def tau (x : S) := ∑ f ∈ trees x, ∏ u ∈ univ.erase x, C.p u (f u)

lemma addArrow (x z : S) :
    tau C x * C.p x z =
    ∑ f : S → S, if Root f x ∧ f x = z then weight C f else 0 := by
  rw [tau,sum_mul,← sum_filter]
  refine sum_bij' (fun f _ => update f x z) (fun f _ => update f x x) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,changeArrow f x z (mem_filter.mp hf).2.1,update_self ..⟩
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,changeArrow f x x (mem_filter.mp hf).2.1,update_self ..⟩
  · intro f hf
    rw [update_idem]
    exact (congrArg (update f x) (mem_filter.mp hf).2.2.symm).trans (update_eq_self ..)
  · intro f hf
    rw [update_idem]
    exact (congrArg (update f x) (mem_filter.mp hf).2.2.symm).trans (update_eq_self ..)
  · intro f _
    unfold weight
    rw [← prod_erase_mul _ _ (mem_univ x),update_self]
    congr 1
    exact prod_congr rfl fun u hu => by rw [update_of_ne (mem_erase.mp hu).1]

lemma balance (y : S) : ∑ x, tau C x * C.p x y = tau C y := by
  let W := ∑ f : S → S, if Root f y then weight C f else 0
  have afterY : W = tau C y := by
    calc
      W = ∑ z, tau C y * C.p y z := by
        simp_rw [addArrow]
        rw [sum_comm]
        apply sum_congr rfl
        intro f _
        by_cases h : Root f y <;> simp [h]
      _ = tau C y := by rw [← mul_sum,C.row,mul_one]
  have beforeY : ∑ x, tau C x * C.p x y = W := by
    simp_rw [addArrow]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    by_cases h : Root f y
    · obtain ⟨x,hx,uniq⟩ := (predecessor f y).mp h
      rw [sum_eq_single x]
      · simp [hx,h]
      · intro z _ hz
        exact ite_eq_right (fun k => hz (uniq z k))
      · simp
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro z _
      apply ite_eq_right
      rintro ⟨hz,he⟩
      apply h
      intro u
      obtain ⟨n,hn⟩ := hz u
      exact ⟨n+1,by rw [iterate_succ_apply',hn,he]⟩
  exact beforeY.trans afterY

def walk (x : S) : ℕ → S → Prop
  | 0, u => u = x
  | n+1, u => ∃ v, 0 < C.p u v ∧ walk x n v

lemma positiveTree (irr : ∀ u v, Reach C u v) (x : S) : 0 < tau C x := by
  have paths (u : S) : ∃ n, walk C x n u := by
    induction irr u x using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,rfl⟩
    | @head u v edge _ ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,v,edge,hn⟩
  let d (u : S) := Nat.find (paths u)
  have nextState (u) : ∃ v, (u = x → v = x) ∧ (u ≠ x → 0 < C.p u v ∧ d v < d u) := by
    by_cases h : u = x
    · exact ⟨x,fun _ => rfl,fun hn => (hn h).elim⟩
    have path : walk C x (d u) u := Nat.find_spec (paths u)
    cases e : d u with
    | zero => rw [e] at path; exact (h path).elim
    | succ n =>
      rw [e] at path
      obtain ⟨v,hv,hp⟩ := path
      exact ⟨v,fun he => (h he).elim,fun _ =>
        ⟨hv,Nat.lt_succ_of_le (Nat.find_min' (paths v) hp)⟩⟩
  choose f hf using nextState
  have rooted : Root f x := by
    intro u
    induction u using (measure d).wf.induction with
    | h u ih =>
      by_cases he : u = x
      · exact ⟨0,he⟩
      obtain ⟨n,hn⟩ := ih (f u) ((hf u).2 he).2
      exact ⟨n+1,by rw [iterate_succ_apply,hn]⟩
  apply sum_pos' (fun g _ => prod_nonneg fun u _ => C.pos u (g u))
  exact ⟨f,mem_filter.mpr ⟨mem_univ _,rooted,(hf x).1 rfl⟩,
    prod_pos fun u hu => ((hf u).2 (mem_erase.mp hu).1).1⟩

/-- lin.positive.stationary.proof-by-trees. Open the cycle at either side of y. -/
theorem stationary [Nonempty S] : ∃ π, Stationary C π := by
  apply reduceClass C
  intro T _ _ _ D irr
  have pos := positiveTree D irr
  exact ⟨_,normalize D (tau D) (fun u => (pos u).le)
    (sum_pos (fun u _ => pos u) univ_nonempty) (balance D)⟩

end Arche.Lessons.MarkovChains.Trees
