import Arche.Lessons.Next.N1Factoring.XItself
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Connected

open Arche.Lessons.Next.N1Factoring.XItself Set Polynomial Topology
noncomputable section

abbrev Functions (S : Set ℝ) := ContinuousMap S ℝ

variable {S : Set ℝ}

lemma values (e : Functions S) : e * e = e ↔ ∀ x : S, e x = 0 ∨ e x = 1 := by
  constructor
  · intro h x
    have a : e x * e x = e x := congrArg (fun g : Functions S => g x) h
    simpa [sub_eq_zero] using (mul_eq_zero.mp (show e x * (e x - 1) = 0 by rw [mul_sub,a,mul_one,sub_self]))
  · intro h
    ext x
    change e x * e x = e x
    rcases h x with hx|hx <;> simp [hx]

/-- At a missing point the function jumping from 1 to 0 is continuous on S. -/
def jump (c : ℝ) (hc : c ∉ S) : Functions S where
  toFun x := if x.val < c then 1 else 0
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hne : x.val ≠ c := fun h => hc (h ▸ x.property)
    have h : ContinuousAt (fun y : S => y.val) x := continuous_subtypeVal.continuousAt
    rcases hne.lt_or_gt with lo|hi
    · exact continuousAt_const.congr (f := fun _ => (1:ℝ))
        ((h.eventually (gt_mem_nhds lo)).mono fun _ hy => (ite_eq_left hy).symm)
    · exact continuousAt_const.congr (f := fun _ => (0:ℝ))
        ((h.eventually (lt_mem_nhds hi)).mono fun _ hy => (ite_eq_right (not_lt.mpr hy.le)).symm)

lemma jump_idem (c : ℝ) (hc : c ∉ S) : jump c hc * jump c hc = jump c hc := by
  rw [values]
  intro x
  change (if x.val < c then (1:ℝ) else 0) = 0 ∨ (if x.val < c then (1:ℝ) else 0) = 1
  split <;> simp

/-- Connectedness is detected by the absence of a nonconstant idempotent.
A function taking both 0 and 1 would also take 1/2 by the intermediate value theorem. -/
theorem criterion (hs : S.Nonempty) :
    Irreducible (X : Polynomial (Functions S)) ↔ IsConnected S := by
  let _ : Nonempty S := hs.to_subtype
  constructor
  · intro irr
    refine ⟨hs,isPreconnected_iff_ordConnected.mpr ⟨?_⟩⟩
    intro x hx y hy c hc
    by_contra gap
    have xc : x < c := lt_of_le_of_ne hc.1 (fun e => gap (e ▸ hx))
    have cy : c ≤ y := hc.2
    rcases idempotents_of irr _ (jump_idem c gap) with z|o
    · have h := congrArg (fun g : Functions S => g ⟨x,hx⟩) z
      simp [jump,xc] at h
    · have h := congrArg (fun g : Functions S => g ⟨y,hy⟩) o
      simp [jump,not_lt.mpr cy] at h
  · intro conn
    let _ := Subtype.preconnectedSpace conn.isPreconnected
    refine irreducible_of fun e he => ?_
    have v := (values e).mp he
    by_cases hz : ∀ x : S, e x = 0
    · exact Or.inl (ContinuousMap.ext hz)
    push Not at hz
    obtain ⟨b,hb⟩ := hz
    right
    ext a
    change e a = 1
    rcases v a with ha|ha
    · obtain ⟨w,hw⟩ := intermediate_value_univ a b e.continuous
        (show (1/2:ℝ) ∈ Icc (e a) (e b) by rw [ha,(v b).resolve_left hb]; norm_num)
      rcases v w with q|q <;> linarith
    · exact ha

abbrev I := Icc (0:ℝ) 1

def u : Functions I := ⟨fun x => max (x.val - 1/2) 0, by fun_prop⟩
def v : Functions I := ⟨fun x => max (1/2 - x.val) 0, by fun_prop⟩

lemma zero_divisors : u ≠ 0 ∧ v ≠ 0 ∧ u * v = 0 := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have := congrArg (fun g : Functions I => g ⟨1,by simp [I]⟩) h
    norm_num [u] at this
  · have := congrArg (fun g : Functions I => g ⟨0,by simp [I]⟩) h
    norm_num [v] at this
  · ext x
    change max (x.val - 1/2) 0 * max (1/2 - x.val) 0 = 0
    rcases le_total x.val (1/2) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]

theorem interval :
    Irreducible (X : Polynomial (Functions I)) ∧ ¬ Prime (X : Polynomial (Functions I)) := by
  have ne : I.Nonempty := nonempty_Icc.mpr zero_le_one
  let _ : Nonempty I := ne.to_subtype
  refine ⟨(criterion ne).mpr ⟨ne,isPreconnected_Icc⟩,fun h => ?_⟩
  have := prime_iff.mp h
  exact (mul_eq_zero.mp zero_divisors.2.2).elim zero_divisors.1 zero_divisors.2.1

abbrev J := I ∪ Icc (2:ℝ) 3

/-- The first factor is X on the left interval and 1 on the right,
and the second factor has these roles reversed. -/
theorem two_intervals :
    ∃ e : Functions J, (∀ x : J, x.val ∈ I → e x = 1) ∧
      (∀ x : J, x.val ∈ Icc (2:ℝ) 3 → e x = 0) ∧
      X = (C e * X + C (1-e)) * (C (1-e) * X + C e) ∧
      ¬ IsUnit (C e * X + C (1-e)) ∧ ¬ IsUnit (C (1-e) * X + C e) := by
  have gap : (3/2:ℝ) ∉ J := by norm_num [J,I]
  let e := jump _ gap
  have he : e*e = e := jump_idem _ _
  have l (x : J) (hx : x.val ∈ I) : e x = 1 := ite_eq_left (by linarith [hx.2] : x.val < 3/2)
  have r (x : J) (hx : x.val ∈ Icc (2:ℝ) 3) : e x = 0 :=
    ite_eq_right (by linarith [hx.1] : ¬ x.val < 3/2)
  refine ⟨e,l,r,Arche.Lessons.Next.N1Factoring.XItself.split he,fun h => ?_,fun h => ?_⟩
  · have eq := not_unit_factor he h
    have a := l ⟨0,by simp [J,I]⟩ (by simp [I])
    simp [eq] at a
  · have eq := not_unit_factor (e := 1-e) (by linear_combination he)
      (by rwa [sub_sub_cancel])
    have a := r ⟨2,by norm_num [J,I]⟩ (by norm_num)
    have b : e = 1 := sub_eq_zero.mp eq |>.symm
    simp [b] at a

theorem certificate :
    (∀ S : Set ℝ, S.Nonempty → (Irreducible (X : Polynomial (Functions S)) ↔ IsConnected S)) ∧
    Irreducible (X : Polynomial (Functions I)) ∧ ¬ Prime (X : Polynomial (Functions I)) :=
  ⟨fun _ => criterion,interval⟩

end
end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Connected
