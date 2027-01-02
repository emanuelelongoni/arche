import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Blocks
import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Words

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Trace
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared


variable {m : ℕ}

lemma zero : Stable (0 : R m) 0 := by
  refine ⟨0,fun _ _ _ _ => ?_⟩
  simp [block,entry]

lemma plus {x y : R m} {a b : K m} (h : Stable x a) (k : Stable y b) :
    Stable (x+y) (a+b) := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,v⟩ := k
  refine ⟨max i j,fun N t w hw => ?_⟩
  rw [← u N ((le_max_left _ _).trans t) w hw,
      ← v N ((le_max_right _ _).trans t) w hw]
  simp [block,entry,Finset.sum_add_distrib]

lemma unique {x : R m} {a b : K m} (h : Stable x a) (k : Stable x b) : a = b := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,v⟩ := k
  exact (u _ (le_max_left i j) 1 le_rfl).symm.trans (v _ (le_max_right i j) 1 le_rfl)

lemma exists_value (hm : 3 ≤ m) (x : R m) : ∃ v, Stable x v := by
  induction Words.normal hm x with
  | zero => exact ⟨0,zero⟩
  | single a b => exact ⟨_,Blocks.stabilized hm a b⟩
  | add _ _ u v =>
    obtain ⟨i,a⟩ := u
    obtain ⟨j,b⟩ := v
    exact ⟨i+j,plus a b⟩

/-- The diagonal sum is chosen for the endomorphism itself.
Uniqueness for overlapping blocks removes all dependence on the choice. -/
def τ (hm : 3 ≤ m) : R m →+ K m where
  toFun x := (exists_value hm x).choose
  map_zero' := unique (exists_value hm 0).choose_spec zero
  map_add' x y := unique (exists_value hm (x+y)).choose_spec
    (plus (exists_value hm x).choose_spec (exists_value hm y).choose_spec)

lemma stable (hm : 3 ≤ m) (x : R m) : Stable x (τ hm x) :=
  (exists_value hm x).choose_spec

lemma value (hm : 3 ≤ m) (a b : Word m) :
    τ hm (term a b) = if a = b then 1 else 0 :=
  unique (stable hm _) (Blocks.stabilized hm a b)

lemma identity (hm : 3 ≤ m) : τ hm 1 = 1 := by
  rw [← Words.empty,value,ite_eq_left rfl]

lemma value_one (hm : 3 ≤ m) (a b : Word m) :
    τ hm (term a b) = 1 ↔ a = b := by
  rw [value]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (one_ne hm).symm h
lemma binary (hm : 3 ≤ m) (a b c d : Word m) :
    τ hm (term a b * term c d) = 0 ∨ τ hm (term a b * term c d) = 1 := by
  by_cases l : ∃ t, c = b++t
  · obtain ⟨t,rfl⟩ := l
    rw [Words.times_right,value]; split_ifs <;> simp
  by_cases r : ∃ t, b = c++t
  · obtain ⟨t,rfl⟩ := r
    rw [Words.times_left,value]; split_ifs <;> simp
  left
  rw [Words.times_zero _ _ _ _ l r,map_zero]

lemma rotate (hm : 3 ≤ m) (a b c d : Word m) (e : τ hm (term a b * term c d) = 1) :
    τ hm (term c d * term a b) = 1 := by
  by_cases l : ∃ t, c = b++t
  · obtain ⟨t,rfl⟩ := l
    rw [Words.times_right,value_one] at e
    subst d
    rw [Words.times_left,value_one]
  by_cases r : ∃ t, b = c++t
  · obtain ⟨t,rfl⟩ := r
    rw [Words.times_left,value_one] at e
    subst a
    rw [Words.times_right,value_one]
  rw [Words.times_zero _ _ _ _ l r,map_zero] at e
  exact ((one_ne hm) e.symm).elim

lemma cyclic_terms (hm : 3 ≤ m) (a b c d : Word m) :
    τ hm (term a b * term c d) = τ hm (term c d * term a b) := by
  rcases binary hm a b c d with u|u
  · rcases binary hm c d a b with v|v
    · exact u.trans v.symm
    · exact (rotate hm _ _ _ _ v).trans v.symm
  · exact u.trans (rotate hm _ _ _ _ u).symm

theorem cyclic (hm : 3 ≤ m) (x y : R m) : τ hm (x*y) = τ hm (y*x) := by
  induction Words.normal hm x with
  | zero => rw [zero_mul,mul_zero]
  | add _ _ u v => rw [add_mul,mul_add,map_add,map_add,u,v]
  | single a b =>
    induction Words.normal hm y with
    | zero => rw [mul_zero,zero_mul]
    | add _ _ u v => rw [mul_add,add_mul,map_add,map_add,u,v]
    | single c d => exact cyclic_terms hm a b c d
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Trace
