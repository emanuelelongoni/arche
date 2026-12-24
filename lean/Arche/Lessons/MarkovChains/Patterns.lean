import Mathlib
import Arche.Lessons.MarkovChains.HittingFinite

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Patterns
open HittingFinite (Chain Reach q geometric)

/-- From no useful suffix (0), H leads to 1 and T to 0.
From 1 one outcome completes the pattern (2), the other leads to r. -/
def coin (r : Fin 3) : Chain (Fin 3) where
  p := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1/2 else 0) + (if j = 1 then 1/2 else 0)
    else if i = 1 then (if j = 2 then 1/2 else 0) + (if j = r then 1/2 else 0)
    else if j = 2 then 1 else 0
  pos := by
    intro i j
    simp only [Matrix.of_apply]
    split_ifs <;> norm_num
  row := by
    intro i
    fin_cases i <;> simp [sum_add_distrib] <;> norm_num

def waitTime (r i : Fin 3) := ∑' t, q (coin r) {2} t i

lemma finiteEquations (r : Fin 3) (hr : r ≠ 2) :
    waitTime r 0 = 1 + waitTime r 1 / 2 + waitTime r 0 / 2 ∧
    waitTime r 1 = 1 + waitTime r r / 2 := by
  have one : Reach (coin r) 1 2 := .single (by norm_num [coin,Ne.symm hr])
  have reach (x : Fin 3) : ∃ a ∈ ({2} : Finset (Fin 3)), Reach (coin r) x a := by
    refine ⟨2,by simp,?_⟩
    fin_cases x
    · exact one.head (by norm_num [coin])
    · exact one
    · exact .refl
  obtain ⟨_,_,_,_,_,_,hs⟩ := (geometric (coin r) {2} reach).1
  have first (i) (hi : i ≠ 2) :
      waitTime r i = 1 + ∑ j, (coin r).p i j * waitTime r j := by
    unfold waitTime
    rw [(hs i).tsum_eq_zero_add]
    simp only [q,mem_singleton,hi,ite_false]
    rw [Summable.tsum_finsetSum (fun j _ => (hs j).mul_left ((coin r).p i j))]
    simp only [tsum_mul_left]
  have doneState : waitTime r 2 = 0 := by
    unfold waitTime
    have h (t) : q (coin r) {2} t 2 = 0 := by cases t <;> simp [q]
    simp [h]
  have u := first 0 (by decide)
  have v := first 1 (by decide)
  simp [coin,add_mul,sum_add_distrib,doneState] at u v
  constructor <;> linarith

/-- x.prob.chains.patterns.solution. HH resets on T and HT retains H on H. -/
theorem patterns : waitTime 0 0 = 6 ∧ waitTime 1 0 = 4 := by
  constructor
  · obtain ⟨u,v⟩ := finiteEquations 0 (by decide)
    have first : waitTime 0 0 = 2 + waitTime 0 1 := by linarith
    have reset : waitTime 0 0 = 3 + waitTime 0 0 / 2 := by linarith
    linarith
  · obtain ⟨u,v⟩ := finiteEquations 1 (by decide)
    have retain : waitTime 1 1 = 2 := by linarith
    linarith

end Arche.Lessons.MarkovChains.Patterns
